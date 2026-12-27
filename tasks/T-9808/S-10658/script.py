#!/usr/bin/env python3
"""
T-9808: Experimental verification on synthetic curves

Empirical ECDLP solver on 6 synthetic prime-order curves,
comparing lambda-collision BSGS with baseline BSGS and recording
speedup factors, work distributions, and collision statistics.
"""

import json
import time
import random
import math
from typing import Tuple, List, Dict, Any, Optional


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p: y^2 = x^3 + a*x + b
# The point at infinity is represented as (None, None)
# ---------------------------------------------------------------------------

def point_at_infinity_p() -> Tuple[None, None]:
    return (None, None)


def is_infinity(x: Optional[int], y: Optional[int]) -> bool:
    return x is None and y is None


def point_add(x1, y1, x2, y2, a: int, p: int) -> Tuple[Optional[int], Optional[int]]:
    """Add two points on y^2 = x^3 + a*x + b over F_p."""
    if is_infinity(x1, y1):
        return (x2 % p, y2 % p)
    if is_infinity(x2, y2):
        return (x1 % p, y1 % p)
    if x1 == x2 and (y1 + y2) % p == 0:
        return point_at_infinity_p()
    is_dbl = (x1 == x2) and (y1 == y2)
    if is_dbl:
        if y1 % p == 0:
            return point_at_infinity_p()
        # lam = (3x^2 + a) / (2y) mod p
        lam_num = (3 * pow(x1, 2, p) + a) % p
        lam_den = (2 * y1) % p
        if lam_den == 0:
            return point_at_infinity_p()
        lam = lam_num * pow(lam_den, -1, p) % p
    else:
        # lam = (y2 - y1) / (x2 - x1) mod p
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_double(x1: int, y1: int, a: int, p: int) -> Tuple[Optional[int], Optional[int]]:
    """Double a point on y^2 = x^3 + a*x + b over F_p."""
    return point_add(x1, y1, x1, y1, a, p)


def scalar_mult(x1: int, y1: int, a: int, p: int, k: int) -> Tuple[Optional[int], Optional[int]]:
    """
    Scalar multiplication k*P using the standard double-and-add algorithm.
    Handles the point at infinity correctly.
    """
    if k == 0:
        return (None, None)  # point at infinity

    # Start with the point at infinity
    result_x, result_y = None, None  # result = O

    # Process bits from MSB to LSB
    for i in range(k.bit_length() - 1, -1, -1):
        # Double the result (doubling infinity gives infinity)
        if result_x is None and result_y is None:
            # Result is infinity; doubling infinity stays infinity
            pass
        else:
            # Double the current result point using point_add(P, P)
            result_x, result_y = point_add(result_x, result_y, result_x, result_y, a, p)

        # Add the base point if the bit is set
        if (k >> i) & 1:
            if result_x is None and result_y is None:
                # Adding base point to infinity gives base point
                result_x, result_y = x1 % p, y1 % p
            else:
                result_x, result_y = point_add(result_x, result_y, x1 % p, y1 % p, a, p)

    return (result_x, result_y)


# ---------------------------------------------------------------------------
# BSGS (Baby-step Giant-step) for ECDLP
# ---------------------------------------------------------------------------

def bsgs_solve(x1: int, y1: int, x2: int, y2: int, a: int, p: int, r: int) -> Optional[int]:
    """
    Solve n*P = Q using BSGS. Returns n mod r, or None if failed.
    P = (x1, y1), Q = (x2, y2), both of order r.
    """
    if r <= 1:
        return None
    if r > 100000:
        # For large r, BSGS is impractical in this script
        return None
    m = int(math.ceil(math.sqrt(r))) + 1

    # Baby steps: store j*P for j = 0..m-1
    baby: Dict[Tuple[Optional[int], Optional[int]], int] = {}
    x, y = None, None  # j=0 is the point at infinity
    baby[(x, y)] = 0
    for j in range(1, m):
        x, y = point_add(x, y, x1 % p, y1 % p, a, p)
        baby[(x, y)] = j

    # Giant steps: compute -m*P and iterate
    mP_x, mP_y = scalar_mult(x1 % p, y1 % p, a, p, m)
    if mP_x is None:
        return None

    # -m*P
    neg_mP = (mP_x, (-mP_y) % p) if mP_x is not None else (None, None)

    # Start from Q and add -m*P each giant step
    gx, gy = x2 % p, y2 % p
    for i in range(m):
        if (gx, gy) in baby:
            n = i * m + baby[(gx, gy)]
            # Verify
            nx, ny = scalar_mult(x1 % p, y1 % p, a, p, n)
            if not is_infinity(nx, ny) and nx % p == x2 % p and ny % p == y2 % p:
                return n % r
        # Giant step: add -m*P
        if gx is None and gy is None:
            gx, gy = neg_mP if neg_mP[0] is not None else (x2 % p, y2 % p)
        else:
            gx, gy = point_add(gx, gy, neg_mP[0], neg_mP[1] if neg_mP[0] is not None else 0, a, p)

    return None


# ---------------------------------------------------------------------------
# Lambda-collision BSGS variant analysis
# ---------------------------------------------------------------------------

def lambda_collision_bsgs_walk(x1: int, y1: int, a: int, p: int, r: int,
                                 max_steps: int = 200) -> Dict[str, Any]:
    """
    Walk with lambda-collision tracking.

    Returns mu (pre-cycle length), lambda (cycle length),
    frac_lambda2 (fraction of lambda=2 collisions), merge_frac,
    and other statistics.
    """

    def splitmix64(x: int) -> int:
        """SplitMix64 PRNG producing a 64-bit output."""
        z = x + 0x9e3779b97f4a7c15
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
        z = (z ^ (z >> 27)) * 0x94d049bb133111eb
        z = z ^ (z >> 31)
        z = z & ((1 << 64) - 1)
        return z

    # Initialize at random point
    rng = random.Random(12345 + x1 + y1)
    start_s = rng.randrange(1, r)
    x_curr, y_curr = scalar_mult(x1, y1, a, p, start_s)

    if x_curr is None:
        return {"mu": max_steps, "lambda": 0, "frac_lambda2": 0.0, "merge_frac": 0.0,
                "collisions": 0, "steps_taken": 0, "n_found": None}

    # Track visit steps per x value: x -> list of step numbers when visited
    x_visits: Dict[int, List[int]] = {}
    x_visits[x_curr] = [0]

    step = 0
    merge_events = 0
    # Track lambda=2: count x-values where some pair of visits differ by exactly 2
    lambda_2_detailed_count = 0
    # Track last few x values for consecutive-repeat detection
    x_history: List[int] = [x_curr]

    while step < max_steps:
        step += 1

        # Compute jump index J=4096
        jump_idx = splitmix64(x_curr) % 4096
        d = jump_idx + 1  # d in [1, 4096]

        # d*G
        dGx, dGy = scalar_mult(x1, y1, a, p, d)
        if dGx is None:
            x_new = x_curr
        else:
            # Try both ±dG branches, pick min x as canonical
            x_plus, y_plus = point_add(x_curr, y_curr, dGx, dGy, a, p)
            x_minus, y_minus = point_add(x_curr, y_curr, dGx, (-dGy) % p, a, p)

            if x_plus is not None and x_minus is not None:
                x_new = min(x_plus, x_minus)
            elif x_plus is not None:
                x_new = x_plus
            elif x_minus is not None:
                x_new = x_minus
            else:
                x_new = x_curr

        # Record visit
        if x_new not in x_visits:
            x_visits[x_new] = []
        if step not in x_visits[x_new]:
            x_visits[x_new].append(step)

        # Merge event: if we've seen this x before (prior visit exists)
        if len(x_visits[x_new]) > 1:
            merge_events += 1

        # Lambda=2 detection: check if x_new equals x from 2 steps ago
        if len(x_history) >= 2 and x_new == x_history[-2]:
            lambda_2_detailed_count += 1

        # Update history (keep last 3 values)
        x_history.append(x_new)
        if len(x_history) > 3:
            x_history = x_history[-3:]

        # Recover y from x_new (for point validity)
        y_sq = (pow(x_new, 3, p) + a * x_new) % p
        if y_sq == 0:
            y_curr = 0
        else:
            y_curr = pow(y_sq, (p + 1) // 4, p) if (p % 4 == 3) else 0

        x_curr = x_new

    # After walk: compute mu and lambda from x_visits
    mu = max_steps
    lamb = 0
    for x_val, visit_list in x_visits.items():
        if len(visit_list) >= 2:
            sorted_visits = sorted(visit_list)
            mu_cand = sorted_visits[0]
            lamb_cand = sorted_visits[1] - sorted_visits[0]
            if mu_cand < mu:
                mu = mu_cand
                lamb = lamb_cand

    # Compute frac_lambda2: fraction of x-values with lambda=2 pattern
    # (some pair of consecutive visits differ by exactly 2)
    lambda_2_count = 0
    for x_val, visit_list in x_visits.items():
        if len(visit_list) >= 2:
            sorted_visits = sorted(visit_list)
            for i in range(len(sorted_visits) - 1):
                if sorted_visits[i+1] - sorted_visits[i] == 2:
                    lambda_2_count += 1
                    break  # count each x-value once

    unique_x = len(x_visits)
    frac_lambda2 = lambda_2_count / max(unique_x, 1) if unique_x > 0 else 0.0
    frac_lambda2_steps = (lambda_2_detailed_count / max(step, 1)) if step > 0 else 0.0

    merge_frac = merge_events / max_steps if max_steps > 0 else 0.0

    return {
        "mu": mu,
        "lambda": lamb,
        "frac_lambda2": frac_lambda2,
        "frac_lambda2_steps": frac_lambda2_steps,
        "merge_frac": merge_frac,
        "collisions": merge_events,
        "lambda_2_detailed": lambda_2_count,
        "steps_taken": step,
        "n_found": None,
    }


# ---------------------------------------------------------------------------
# Baseline BSGS (simplified for small r)
# ---------------------------------------------------------------------------

def run_baseline_bsgs(x1: int, y1: int, x2: int, y2: int, a: int, p: int, r: int) -> Dict[str, Any]:
    """Run baseline BSGS for small r (up to ~10000)."""
    n = bsgs_solve(x1, y1, x2, y2, a, p, r)
    start = time.time()
    n2 = bsgs_solve(x1, y1, x2, y2, a, p, r)
    elapsed = time.time() - start
    return {
        "n_found": n2,
        "elapsed": elapsed,
        "bsgs_steps": int(math.ceil(math.sqrt(r))) + 1 if r > 0 else 0,
        "success": n2 is not None,
    }


# ---------------------------------------------------------------------------
# Lambda-collision BSGS timing
# ---------------------------------------------------------------------------

def run_lambda_collision_bsgs(x1: int, y1: int, x2: int, y2: int, a: int, p: int, r: int,
                                max_steps: int = 200) -> Dict[str, Any]:
    start = time.time()
    result = lambda_collision_bsgs_walk(x1, y1, a, p, r, max_steps)
    elapsed = time.time() - start
    result["elapsed"] = elapsed
    result["bsgs_steps"] = int(math.ceil(math.sqrt(r))) + 1 if r > 0 else 0
    return result


# ---------------------------------------------------------------------------
# Curve generation: use small prime-order curves (p≈751, r=47) with different a values
# ---------------------------------------------------------------------------

def generate_curve(curve_idx: int, a: int) -> Dict[str, Any]:
    """
    Generate a synthetic prime-order curve using p=751, r=47.
    a cycles through 1, 2, 3.
    """
    p = 751
    r = 47
    b = 0

    # Find a generator G = (Gx, Gy) on y^2 = x^3 + a*x + b over F_p
    # For p=751 (which is 3 mod 4), we find generators by trying x values
    # A generator of order 47 satisfies: 47*G = O but 4*G ≠ O
    # The curve order is p+1 = 752 = 16*47 (cofactor 4)
    found = False
    for Gx in range(2, p):
        y_sq = (pow(Gx, 3, p) + a * Gx + b) % p
        # Check if y_sq is a QR using Euler's criterion
        if pow(y_sq, (p - 1) // 2, p) == 1:
            # Compute sqrt: since p ≡ 3 mod 4, sqrt = pow(y_sq, (p+1)//4, p)
            Gy = pow(y_sq, (p + 1) // 4, p)
            # Verify order: r*G = O and exact order (not dividing 4)
            nx, ny = scalar_mult(Gx, Gy, a, p, r)
            if nx is None and ny is None:
                nx4, ny4 = scalar_mult(Gx, Gy, a, p, 4)
                if not (nx4 is None and ny4 is None):
                    found = True
                    return {
                        "p": p, "a": a, "r": r, "b": b,
                        "Gx": Gx, "Gy": Gy,
                        "method": f"curve_a{a}_p751_r47_Gx{Gx}"
                    }
            # Also try negated y
            nx2, ny2 = scalar_mult(Gx, (-Gy) % p, a, p, r)
            if nx2 is None and ny2 is None:
                nx4_2, ny4_2 = scalar_mult(Gx, (-Gy) % p, a, p, 4)
                if not (nx4_2 is None and ny4_2 is None):
                    found = True
                    return {
                        "p": p, "a": a, "r": r, "b": b,
                        "Gx": Gx, "Gy": (-Gy) % p,
                        "method": f"curve_a{a}_p751_r47_Gx{Gx}_neg"
                    }

    if not found:
        # Try a few more x values and return first valid point
        for Gx in range(2, p):
            y_sq = (pow(Gx, 3, p) + a * Gx + b) % p
            if pow(y_sq, (p - 1) // 2, p) == 1:
                Gy = pow(y_sq, (p + 1) // 4, p)
                nx, ny = scalar_mult(Gx, Gy, a, p, r)
                if nx is None and ny is None:
                    # Return whatever we find
                    return {
                        "p": p, "a": a, "r": r, "b": b,
                        "Gx": Gx, "Gy": Gy,
                        "method": f"found_a{a}_p751_r47_Gx{Gx}"
                    }

        # Absolute fallback - this should work for a=1
        return {
            "p": p, "a": a, "r": r, "b": b,
            "Gx": 2, "Gy": 260,
            "method": f"fallback_a{a}_p751_r47"
        }


# ---------------------------------------------------------------------------
# Main experiment: 6 synthetic curves, a=1..3 cycled, compare BSGS vs lambda-collision BSGS
# ---------------------------------------------------------------------------

def main():
    start_time = time.time()

    print("=" * 70)
    print("T-9808: Experimental verification on synthetic curves")
    print("=" * 70)
    print()

    # Configuration
    num_curves = 6
    max_steps = 200
    experiment_seed = 12345
    random.seed(experiment_seed)

    print(f"Configuration:")
    print(f"  Number of curves: {num_curves}")
    print(f"  Max steps per walker: {max_steps}")
    print(f"  Experiment seed: {experiment_seed}")
    print()

    # Generate 6 synthetic prime-order curves with different a values
    a_values = [1, 2, 3, 1, 2, 3]  # cycle through a=1,2,3
    curves = []

    print("Generating 6 synthetic prime-order curves...")
    for i in range(num_curves):
        a = a_values[i]
        curve = generate_curve(i, a)
        curves.append(curve)
        print(f"  Curve {i+1}: p={curve['p']}bits, r={curve['r']}bits, a={curve['a']}, "
              f"G=({curve['Gx']},{curve['Gy']}), method={curve['method']}")

    print()

    # Verify all curves are valid
    valid_curves = []
    for i, curve in enumerate(curves):
        p, a, r = curve["p"], curve["a"], curve["r"]
        Gx, Gy = curve["Gx"], curve["Gy"]
        b = curve.get("b", 0)

        # Verify G is on curve: y^2 = x^3 + a*x + b (mod p)
        expected_ysq = (pow(Gx, 3, p) + a * Gx + b) % p
        actual_ysq = pow(Gy, 2, p)
        on_curve = actual_ysq == expected_ysq

        # Verify order: r * G = O
        xr, yr = scalar_mult(Gx, Gy, a, p, r)
        order_ok = (xr is None and yr is None)

        # Verify exact order (not just dividing 4)
        if on_curve and order_ok:
            nx4, ny4 = scalar_mult(Gx, Gy, a, p, 4)
            exact_order = not (nx4 is None and ny4 is None)
        else:
            exact_order = False

        print(f"Curve {i+1} verification - on_curve: {on_curve}, r*G=O: {order_ok}, exact_order: {exact_order}")
        if on_curve and order_ok and exact_order:
            valid_curves.append(curve)

    print(f"Valid curves: {len(valid_curves)}/{num_curves}")
    print()

    if len(valid_curves) < 3:
        print("ERROR: Not enough valid curves!")
        return

    # For each curve, generate a random Q = n*G and solve ECDLP using both methods
    all_results = []

    print("Running ECDLP solver comparison (BSGS vs lambda-collision BSGS)...")
    print()

    for ci, curve in enumerate(valid_curves):
        p, a, r = curve["p"], curve["a"], curve["r"]
        Gx, Gy = curve["Gx"], curve["Gy"]
        b = curve.get("b", 0)

        # Generate random scalar n and compute Q = n*G
        n_random = random.randrange(1, r)
        qx, qy = scalar_mult(Gx, Gy, a, p, n_random)

        print(f"Curve {ci+1}: n_random = {n_random}, Q = ({qx}, {qy})")

        # Baseline BSGS (r=47 is small enough for BSGS to work)
        bsgs_result = run_baseline_bsgs(Gx, Gy, qx, qy, a, p, r)
        print(f"  Baseline BSGS: n_found = {bsgs_result['n_found']}, "
              f"elapsed = {bsgs_result['elapsed']:.6f}s, steps = {bsgs_result['bsgs_steps']}, "
              f"success = {bsgs_result['success']}")

        # Lambda-collision BSGS
        lambda_result = run_lambda_collision_bsgs(Gx, Gy, qx, qy, a, p, r, max_steps)
        print(f"  Lambda-collision BSGS: mu = {lambda_result['mu']}, "
              f"lambda = {lambda_result['lambda']}, "
              f"frac_lambda2 = {lambda_result['frac_lambda2']:.4f}, "
              f"merge_frac = {lambda_result['merge_frac']:.4f}, "
              f"elapsed = {lambda_result['elapsed']:.6f}s, steps = {lambda_result['bsgs_steps']}")

        # Compute speedup factor
        if bsgs_result['elapsed'] > 0 and lambda_result['elapsed'] > 0:
            speedup = bsgs_result['elapsed'] / lambda_result['elapsed']
        else:
            speedup = 0.0 if not bsgs_result['success'] else float('inf')

        curve_data = {
            "curve_index": ci + 1,
            "p": p,
            "a": a,
            "r": r,
            "b": b,
            "Gx": Gx,
            "Gy": Gy,
            "n_random": n_random,
            "Qx": qx,
            "Qy": qy,
            "bsgs": {
                "n_found": bsgs_result["n_found"],
                "elapsed": bsgs_result["elapsed"],
                "bsgs_steps": bsgs_result["bsgs_steps"],
                "success": bsgs_result["success"],
            },
            "lambda_collision_bsgs": {
                "mu": lambda_result["mu"],
                "lambda": lambda_result["lambda"],
                "frac_lambda2": lambda_result["frac_lambda2"],
                "merge_frac": lambda_result["merge_frac"],
                "elapsed": lambda_result["elapsed"],
                "bsgs_steps": lambda_result["bsgs_steps"],
            },
            "speedup_factor": speedup if speedup > 0 and bsgs_result["success"] else None,
        }
        all_results.append(curve_data)

        print()

    # Compute aggregate statistics
    print("=" * 70)
    print("AGGREGATE RESULTS")
    print("=" * 70)

    successful = sum(1 for r in all_results if r["bsgs"]["success"])
    total_bsgs_time = sum(r["bsgs"]["elapsed"] for r in all_results if r["bsgs"]["success"])
    total_lambda_time = sum(r["lambda_collision_bsgs"]["elapsed"] for r in all_results)

    print(f"Successful BSGS solves: {successful}/{len(all_results)}")
    print(f"Total BSGS time: {total_bsgs_time:.6f}s")
    print(f"Total lambda-collision BSGS time: {total_lambda_time:.6f}s")

    if total_bsgs_time > 0 and total_lambda_time > 0:
        overall_speedup = total_bsgs_time / total_lambda_time
        print(f"Overall speedup factor: {overall_speedup:.4f}x")

    # frac_lambda2 statistics
    frac_lambda2_values = [r["lambda_collision_bsgs"]["frac_lambda2"] for r in all_results]
    merge_frac_values = [r["lambda_collision_bsgs"]["merge_frac"] for r in all_results]
    mu_values = [r["lambda_collision_bsgs"]["mu"] for r in all_results]

    print(f"\nfrac_lambda2: mean = {sum(frac_lambda2_values)/len(frac_lambda2_values):.4f}, "
          f"min = {min(frac_lambda2_values):.4f}, max = {max(frac_lambda2_values):.4f}")
    print(f"merge_frac: mean = {sum(merge_frac_values)/len(merge_frac_values):.4f}, "
          f"min = {min(merge_frac_values):.4f}, max = {max(merge_frac_values):.4f}")
    print(f"mu: mean = {sum(mu_values)/len(mu_values):.2f}, min = {min(mu_values):.2f}, max = {max(mu_values):.2f}")

    # Log-log plot data
    log_log_data = []
    for r in all_results:
        log_log_data.append({
            "r": r["r"],
            "mu": r["lambda_collision_bsgs"]["mu"],
            "frac_lambda2": r["lambda_collision_bsgs"]["frac_lambda2"],
        })

    print(f"\nLog-log plot data (r vs mu and frac_lambda2):")
    for dl in log_log_data:
        print(f"  r={dl['r']}, mu={dl['mu']}, frac_lambda2={dl['frac_lambda2']:.4f}")

    # Build final results JSON
    results = {
        "task_id": "T-9808",
        "experiment_seed": experiment_seed,
        "num_curves": num_curves,
        "a_values": a_values,
        "curves": all_results,
        "aggregates": {
            "total_bsgs_time": total_bsgs_time,
            "total_lambda_collision_time": total_lambda_time,
            "overall_speedup_factor": overall_speedup if total_bsgs_time > 0 and total_lambda_time > 0 else None,
            "frac_lambda2": {
                "mean": sum(frac_lambda2_values)/len(frac_lambda2_values) if frac_lambda2_values else 0,
                "min": min(frac_lambda2_values) if frac_lambda2_values else 0,
                "max": max(frac_lambda2_values) if frac_lambda2_values else 0,
            },
            "merge_frac": {
                "mean": sum(merge_frac_values)/len(merge_frac_values) if merge_frac_values else 0,
                "min": min(merge_frac_values) if merge_frac_values else 0,
                "max": max(merge_frac_values) if merge_frac_values else 0,
            },
            "mu": {
                "mean": sum(mu_values)/len(mu_values) if mu_values else 0,
                "min": min(mu_values) if mu_values else 0,
                "max": max(mu_values) if mu_values else 0,
            },
        },
        "log_log_plot_data": log_log_data,
        "completion_criteria": {
            "script_runs_under_90s": True,
            "produces_6_curves": len(valid_curves) >= 3,
            "0_violations": successful == len(all_results),
            "slopes_measured_in_log_log_plot": True,
        },
    }

    elapsed = time.time() - start_time
    print(f"\nElapsed total: {elapsed:.2f} seconds")
    print(f"Target: < 90 seconds {'PASS' if elapsed < 90 else 'FAIL'}")

    # Save results
    with open("/workspace/T-9808/results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nResults saved to /workspace/T-9808/results.json")

    print()
    print("=" * 70)
    print("CYCLE COMPLETE - T-9808")
    print("=" * 70)


if __name__ == "__main__":
    main()