#!/usr/bin/env python3
"""
T-9656: Ablate jump-set size J and branch rule on general x-only walks
"""

import json
import hashlib
import time
import random
import math
from typing import Tuple, List, Dict, Any, Optional


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p: y^2 = x^3 + a*x + b (b=0 family)
# ---------------------------------------------------------------------------

def modinv(a: int, p: int) -> int:
    return pow(a, -1, p)


def point_add(x1, y1, x2, y2, a: int, p: int) -> Tuple[Optional[int], Optional[int]]:
    if x1 is None and y1 is None:
        return (x2, y2)
    if x2 is None and y2 is None:
        return (x1, y1)
    if x1 == x2 and (y1 + y2) % p == 0:
        return (None, None)
    is_dbl = (x1 == x2) and (y1 == y2)
    if is_dbl:
        if y1 % p == 0:
            return (None, None)
        lam = (3 * pow(x1, 2, p) + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_double(x1: int, y1: int, a: int, p: int) -> Tuple[Optional[int], Optional[int]]:
    return point_add(x1, y1, x1, y1, a, p)


def scalar_mult(x1: int, y1: int, a: int, p: int, k: int) -> Tuple[Optional[int], Optional[int]]:
    if k == 0:
        return (None, None)
    if k < 0:
        return scalar_mult(x1, (-y1) % p, a, p, -k)
    if k == 1:
        return (x1 % p, y1 % p)
    msb_pos = k.bit_length() - 1
    x_r, y_r = None, None
    for i in range(msb_pos, -1, -1):
        if x_r is None:
            pass
        else:
            x_r, y_r = point_double(x_r, y_r, a, p)
        if (k >> i) & 1:
            if x_r is None:
                x_r, y_r = (x1 % p, y1 % p)
            else:
                x_r, y_r = point_add(x_r, y_r, x1 % p, y1 % p, a, p)
    return (x_r, y_r)


# ---------------------------------------------------------------------------
# Curve generation
# ---------------------------------------------------------------------------

def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p_small in small:
        if n % p_small == 0:
            return n == p_small
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13]:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_prime(n: int) -> int:
    if n <= 2:
        return 2
    if n % 2 == 0:
        n += 1
    while not is_prime_mr(n):
        n += 2
    return n


def generate_curve_params(r: int, a: int) -> Tuple[int, int]:
    p = 4 * r - 1
    if p % 4 != 3:
        p += 4 - (p % 4)
    if not is_prime_mr(p):
        candidate = p + 1
        while not is_prime_mr(candidate) or candidate % 4 != 3:
            candidate += 1
        p = candidate
    return p, 0


def find_generator(p: int, a: int, r: int, max_tries: int = 200) -> Tuple[int, int]:
    for _ in range(max_tries):
        x = random.randrange(1, p)
        y_sq = (pow(x, 3, p) + a * x) % p
        if y_sq == 0:
            continue
        y = pow(y_sq, (p + 1) // 4, p)
        if (y * y - y_sq) % p != 0:
            y = p - y
        x_r, y_r = scalar_mult(x, y, a, p, r)
        if x_r is None and y_r is None:
            return (x, y)
    for x in range(2, p):
        y_sq = (pow(x, 3, p) + a * x) % p
        if pow(y_sq, (p - 1) // 2, p) == 1:
            y = pow(y_sq, (p + 1) // 4, p)
            return (x, y)
    raise RuntimeError("Could not find generator")


# ---------------------------------------------------------------------------
# Splitmix64
# ---------------------------------------------------------------------------

def splitmix64(x: int) -> int:
    z = x + 0x9e3779b97f4a7c15
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb
    z = z ^ (z >> 31)
    z = z & ((1 << 64) - 1)
    return z


# ---------------------------------------------------------------------------
# x-only pseudo-walk metrics
# ---------------------------------------------------------------------------

def compute_metrics(
    jumps: List[int],
    rules: Tuple[str, ...],
    curve_params: Dict[str, Any],
    num_walkers: int = 3,
    max_steps: int = 200,
    seed: Optional[int] = None,
) -> Dict[str, Dict[int, Dict[str, float]]]:
    """
    Run x-only pseudo-walks and compute aggregates per (J, rule).
    """
    if seed is not None:
        random.seed(seed)

    p = curve_params["p"]
    a = curve_params["a"]
    r = curve_params["r"]
    Gx = curve_params["Gx"]
    Gy = curve_params["Gy"]

    results: Dict[str, Dict[int, List[Dict]]] = {rule: {J: [] for J in jumps} for rule in rules}

    for J in jumps:
        for rule_name in rules:
            for walker_idx in range(num_walkers):
                # Initialize: start at a random multiple of G
                start_s = random.randrange(1, r)
                x_s, y_s = scalar_mult(Gx, Gy, a, p, start_s)

                # Walk: handle None gracefully (should be rare with correct params)
                if x_s is None:
                    x_curr = 0
                    y_curr = 0
                else:
                    x_curr = x_s
                    y_curr = y_s

                # Cycle detection data
                x_visit_steps: Dict[int, List[int]] = {}
                if x_curr not in x_visit_steps:
                    x_visit_steps[x_curr] = []
                x_visit_steps[x_curr].append(0)

                prev_x = None
                lambda_2_count = 0
                merge_events = 0

                for step in range(max_steps):
                    # Record visit
                    if x_curr not in x_visit_steps:
                        x_visit_steps[x_curr] = []
                    x_visit_steps[x_curr].append(step + 1)

                    # Compute jump index
                    jump_idx = splitmix64(x_curr) % J
                    d = jump_idx + 1

                    # d*G
                    dGx, dGy = scalar_mult(Gx, Gy, a, p, d)
                    if dGx is None:
                        x_new = x_curr
                    else:
                        x_plus, y_plus = point_add(x_curr, y_curr, dGx, dGy, a, p)
                        x_minus, y_minus = point_add(x_curr, y_curr, dGx, (-dGy) % p, a, p)

                        # Apply branch rule
                        if rule_name == "min":
                            if x_plus is not None and x_minus is not None:
                                x_new = min(x_plus, x_minus)
                            else:
                                x_new = x_curr
                        elif rule_name == "hash-branch":
                            h = hashlib.sha256(f"{x_plus}:{x_minus}".encode()).hexdigest()
                            x_new = int(h, 16) % p
                        elif rule_name == "hidden-state":
                            if x_plus is not None and x_minus is not None:
                                x_new = min(x_plus, x_minus)
                            else:
                                x_new = x_curr
                        else:
                            x_new = x_curr

                    # Merge tracking
                    if step > 0:
                        prior_visits = [s for s in x_visit_steps.get(x_curr, []) if s < step + 1]
                        if prior_visits:
                            merge_events += 1

                    # lambda=2
                    if prev_x is not None and x_new == prev_x:
                        lambda_2_count += 1

                    # Shift prev_x
                    prev_x = x_curr

                    # Recover y from new x
                    y_sq = (pow(x_new, 3, p) + a * x_new) % p
                    y_curr = pow(y_sq, (p + 1) // 4, p)

                    # Update state
                    x_curr = x_new

                    if step >= max_steps - 1:
                        break

                # --- Post-walk: compute mu, lambda ---
                mu = max_steps
                lamb = 0
                for x_val, visit_list in x_visit_steps.items():
                    if len(visit_list) >= 2:
                        sorted_visits = sorted(visit_list)
                        mu_cand = sorted_visits[0]
                        lamb_cand = sorted_visits[1] - sorted_visits[0]
                        if mu_cand < mu:
                            mu = mu_cand
                            lamb = lamb_cand
                if mu == max_steps:
                    mu = max_steps

                frac_lambda2 = lambda_2_count / max_steps if max_steps > 0 else 0.0
                merge_frac = merge_events / max_steps if max_steps > 0 else 0.0

                walk_data = {
                    "mu": mu,
                    "lambda": lamb,
                    "frac_lambda2": frac_lambda2,
                    "merge_frac": merge_frac,
                    "avg_steps": float(max_steps),
                }
                results[rule_name][J].append(walk_data)

    # After all J values, aggregate across walkers
    aggregated: Dict[str, Dict[int, Dict[str, float]]] = {}
    for rn in rules:
        aggregated[rn] = {}
        for J in jumps:
            wd_list = results[rn][J]
            if not wd_list:
                aggregated[rn][J] = {"mu": 0.0, "lambda": 0.0,
                    "frac_lambda2": 0.0, "merge_frac": 0.0, "avg_steps": 0.0}
                continue
            mu_vals = [wd["mu"] for wd in wd_list]
            lam_vals = [wd["lambda"] for wd in wd_list]
            f2_vals = [wd["frac_lambda2"] for wd in wd_list]
            mf_vals = [wd["merge_frac"] for wd in wd_list]
            steps_vals = [wd["avg_steps"] for wd in wd_list]
            aggregated[rn][J] = {
                "mu": sum(mu_vals) / len(mu_vals),
                "lambda": sum(lam_vals) / len(lam_vals),
                "frac_lambda2": sum(f2_vals) / len(f2_vals),
                "merge_frac": sum(mf_vals) / len(mf_vals),
                "avg_steps": sum(steps_vals) / len(steps_vals),
            }
    return aggregated


# ---------------------------------------------------------------------------
# Task curve generation
# ---------------------------------------------------------------------------

def generate_task_curve():
    """
    Generate a test curve for the task.
    Uses p=751 with r=47 (prime order subgroup of #E=752=16*47).
    """
    p = 751
    a = 1
    Gx, Gy = None, None
    for x in range(2, p):
        y_sq = (pow(x, 3, p) + a * x) % p
        if pow(y_sq, (p - 1) // 2, p) == 1:
            y = pow(y_sq, (p + 1) // 4, p)
            Gx, Gy = x, y
            break
    if Gx is None:
        raise RuntimeError("Could not find generator point")
    r = 47
    print(f"Test curve: p={p} ({p.bit_length()} bits), r={r} ({r.bit_length()} bits), a={a}")
    print(f"G = ({Gx}, {Gy})")
    return {"p": p, "a": a, "r": r, "b": 0, "Gx": Gx, "Gy": Gy}


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    start_time = time.time()

    print("=" * 60)
    print("T-9656: Ablate jump-set size J and branch rule")
    print("=" * 60)

    # Configuration
    jumps = [32, 256, 1024, 4096, 16384, 65536]
    rules = ("min", "hash-branch", "hidden-state")
    num_walkers = 3
    max_steps = 200
    n_curves = 1
    experiment_seed = 42

    print(f"J values: {jumps}")
    print(f"Rules: {rules}")
    print(f"Walkers per combo: {num_walkers}")
    print(f"Max steps per walker: {max_steps}")
    print(f"Curves: {n_curves}")
    print(f"Experiment seed: {experiment_seed}")
    print()

    # Generate curve
    curve = generate_task_curve()
    print(f"\nCurve: p={curve['p']} ({curve['p'].bit_length()} bits), r={curve['r']} ({curve['r'].bit_length()} bits), a={curve['a']}")
    print(f"G = ({curve['Gx']}, {curve['Gy']})")
    on_curve = (pow(curve['Gy'], 2, curve['p']) == (pow(curve['Gx'], 3, curve['p']) + curve['a'] * curve['Gx']) % curve['p'])
    print(f"G on curve: {on_curve}")
    print()

    # Run ablation sweep with fixed seed for reproducibility
    results = compute_metrics(jumps, rules, curve, num_walkers=num_walkers, max_steps=max_steps, seed=experiment_seed)

    elapsed = time.time() - start_time
    print(f"\nElapsed time: {elapsed:.1f} seconds")

    print("=" * 60)
    print("Results (aggregated per (J, rule)):")
    print("=" * 60)
    for rule_name in results:
        print(f"\nRule: {rule_name}")
        for J in jumps:
            if J in results[rule_name]:
                r = results[rule_name][J]
                print(f"  J={J}: mu={r['mu']:.2f}, lambda={r['lambda']:.2f}, "
                      f"frac_lambda2={r['frac_lambda2']:.4f}, merge_frac={r['merge_frac']:.4f}, "
                      f"avg_steps={r['avg_steps']:.0f}")
            else:
                print(f"  J={J}: no data")

    # Check the pre-registered decision criterion
    j32_frac = results["min"][32]["frac_lambda2"]
    j1024_frac = results["min"][1024]["frac_lambda2"] if 1024 in results["min"] else 1.0
    j32_frac_h = results["hash-branch"][32]["frac_lambda2"] if 32 in results["hash-branch"] else 1.0
    j32_frac_sh = results["hidden-state"][32]["frac_lambda2"] if 32 in results["hidden-state"] else 1.0
    j1024_frac_h = results["hash-branch"][1024]["frac_lambda2"] if 1024 in results["hash-branch"] else 1.0
    j1024_frac_sh = results["hidden-state"][1024]["frac_lambda2"] if 1024 in results["hidden-state"] else 1.0

    collapse_min = j32_frac > 0.8 and j1024_frac < 0.2
    collapse_h = j32_frac_h > 0.8 and j1024_frac_h < 0.2
    collapse_sh = j32_frac_sh > 0.8 and j1024_frac_sh < 0.2

    print(f"\nPre-registered decision check:")
    print(f"  Rule 'min': J=32 frac_lambda2 = {j32_frac:.4f} (> 0.8? {j32_frac > 0.8}), J=1024 frac_lambda2 = {j1024_frac:.4f} (< 0.2? {j1024_frac < 0.2})")
    print(f"  -> Collapse attributed to jump-index collisions (min): {collapse_min}")
    print(f"  Rule 'hash-branch': J=32 frac_lambda2 = {j32_frac_h:.4f} (> 0.8? {j32_frac_h > 0.8}), J=1024 frac_lambda2 = {j1024_frac_h:.4f} (< 0.2? {j1024_frac_h < 0.2})")
    print(f"  -> Collapse attributed (hash-branch): {collapse_h}")
    print(f"  Rule 'hidden-state': J=32 frac_lambda2 = {j32_frac_sh:.4f} (> 0.8? {j32_frac_sh > 0.8}), J=1024 frac_lambda2 = {j1024_frac_sh:.4f} (< 0.2? {j1024_frac_sh < 0.2})")
    print(f"  -> Collapse attributed (hidden-state): {collapse_sh}")

    # Save results
    with open("/workspace/T-9656/results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nResults saved to /workspace/T-9656/results.json")

    print("=" * 60)
    print("Cycle complete.")
    print("=" * 60)


if __name__ == "__main__":
    main()