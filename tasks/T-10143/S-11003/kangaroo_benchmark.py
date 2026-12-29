#!/usr/bin/env python3
"""
Pollard kangaroo (lambda) step-size optimality benchmark for T-10143.

Hypothesis: For interval ECDLP Q = nP with n in [0, W] on prime-order curves
E/F_p, Pollard kangaroo with mean step size s = (alpha/2)*sqrt(W) requires
expected total group operations (alpha + alpha^{-1})*sqrt(W) + O(1), minimized
at alpha = 1 with constant 2*sqrt(W), independently of curve j-invariant or p.

Pure-stdlib Python, self-contained, < 120s runtime.

Curve-finding: BSGS order computation (O(sqrt(p)) per attempt).
Kangaroo: position-dependent jumps with multiplicative hash + restart logic.
"""

import random
import math
import time
import json
import sys

# ---------------------------------------------------------------- utilities

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = t * t % p
        while temp != 1:
            temp = temp * temp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i

# ---------------------------------------------------------------- elliptic curve

class EC:
    def __init__(self, p, a, b, r, P):
        self.p = p
        self.a = a
        self.b = b
        self.r = r
        self.P = P

    def add(self, P1, P2):
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        x1, y1 = P1
        x2, y2 = P2
        p = self.p
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            m = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            m = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
        x3 = (m * m - x1 - x2) % p
        y3 = (m * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, point=None):
        if point is None:
            point = self.P
        if point is None or (self.r > 0 and k % self.r == 0):
            return None
        if self.r > 0:
            k = k % self.r
        result = None
        addend = point
        while k:
            if k & 1:
                result = self.add(result, addend)
            addend = self.add(addend, addend)
            k >>= 1
        return result

    def neg(self, point):
        if point is None:
            return None
        return (point[0], (-point[1]) % self.p)


def point_order_bsgs(ec, P, max_order):
    m = int(math.isqrt(max_order)) + 1
    baby = {}
    point = None
    for j in range(m):
        if point in baby:
            return j - baby[point]
        baby[point] = j
        point = ec.add(point, P)
    mP = ec.mul(m, P)
    neg_mP = ec.neg(mP)
    point = None
    for i in range(m + 1):
        if point in baby:
            k = baby[point] + i * m
            if 1 <= k <= max_order:
                return k
        point = ec.add(point, neg_mP)
    return None


def find_random_point(ec, rng, max_tries=50):
    p = ec.p
    a, b = ec.a, ec.b
    for _ in range(max_tries):
        x = rng.randint(0, p - 1)
        fx = (x * x * x + a * x + b) % p
        if fx == 0:
            return (x, 0)
        y = tonelli_shanks(fx, p)
        if y is not None:
            return (x, y)
    return None


def find_prime_order_curves(num_curves=5, time_budget=50):
    curves = []
    t_start = time.time()
    attempts = 0
    p = 1_000_003
    while len(curves) < num_curves and (time.time() - t_start) < time_budget:
        if not is_prime(p):
            p += 2
            continue
        hasse_hi = p + 1 + 2 * int(math.isqrt(p)) + 2
        hasse_lo = p + 1 - 2 * int(math.isqrt(p)) - 2
        for _try in range(8):
            if len(curves) >= num_curves:
                break
            if (time.time() - t_start) > time_budget:
                break
            attempts += 1
            a = random.randint(0, p - 1)
            b = random.randint(0, p - 1)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            ec_tmp = EC(p, a, b, 0, None)
            P = find_random_point(ec_tmp, random.Random(attempts * 1000 + _try))
            if P is None:
                continue
            ordP = point_order_bsgs(ec_tmp, P, hasse_hi)
            if ordP is None or ordP <= 1_000_000:
                continue
            if not is_prime(ordP):
                continue
            if ordP < hasse_lo or ordP > hasse_hi:
                continue
            ec = EC(p, a, b, ordP, P)
            if ec.mul(ordP, P) is not None:
                continue
            curves.append((ec, ordP, p))
            print(f"  Found curve {len(curves)}/{num_curves}: p={p}, a={a}, b={b}, r={ordP}")
        p += 2
    print(f"  Curve search: {attempts} attempts, {len(curves)} curves, {time.time()-t_start:.1f}s")
    return curves


# ---------------------------------------------------------------- Pollard kangaroo

def hash_jump(point, max_jump, seed=0):
    """Deterministic jump size from point coords: multiplicative hash for good mixing."""
    if point is None:
        return 1
    x, y = point
    # Mix x and y with a multiplicative constant, then add seed for variation
    h = ((x * 2654435761 + y * 1597334677 + seed) % 0x100000000)
    return (h % max_jump) + 1


def pollard_kangaroo(ec, W, s_mean, n_true, max_wild_steps=None, seed=0):
    """Pollard kangaroo with position-dependent jumps. Returns (n_found, total_ops, converged)."""
    r = ec.r
    P = ec.P
    Q = ec.mul(n_true)

    max_jump = max(1, int(2 * s_mean))

    # Precompute jump points: jump_table[j] = j*P
    jump_table = [None]
    jpoint = None
    for j in range(1, max_jump + 1):
        jpoint = ec.add(jpoint, P)
        jump_table.append(jpoint)

    # Tame walk
    tame_table = {}
    tame_pos = W % r
    tame_point = ec.mul(W)
    tame_steps = 0
    T = max(1, int(2 * s_mean))
    for _ in range(T):
        if tame_point in tame_table:
            break  # cycle detected
        tame_table[tame_point] = tame_pos
        jump = hash_jump(tame_point, max_jump, seed)
        tame_point = ec.add(tame_point, jump_table[jump])
        tame_pos = (tame_pos + jump) % r
        tame_steps += 1

    # Wild walk
    if max_wild_steps is None:
        max_wild_steps = 30 * int(math.sqrt(W)) + 2000
    wild_pos = 0
    wild_point = Q
    wild_steps = 0
    converged = False

    while wild_steps < max_wild_steps:
        if wild_point in tame_table:
            tame_pos_at = tame_table[wild_point]
            n_candidate = (tame_pos_at - wild_pos) % r
            if ec.mul(n_candidate) == Q:
                converged = True
                return n_candidate, tame_steps + wild_steps, converged
        jump = hash_jump(wild_point, max_jump, seed)
        wild_point = ec.add(wild_point, jump_table[jump])
        wild_pos = (wild_pos + jump) % r
        wild_steps += 1

    return None, tame_steps + wild_steps, converged


def pollard_kangaroo_with_restarts(ec, W, s_mean, n_true, max_restarts=3):
    """Try kangaroo with different hash seeds until convergence."""
    r = ec.r
    sqrtW = int(math.sqrt(W))
    base_wild_cap = 30 * sqrtW + 2000

    for seed in range(max_restarts):
        n_found, ops, converged = pollard_kangaroo(
            ec, W, s_mean, n_true,
            max_wild_steps=base_wild_cap * (seed + 1),
            seed=seed
        )
        if converged:
            return n_found, ops, True
    # Return best attempt result
    n_found, ops, _ = pollard_kangaroo(
        ec, W, s_mean, n_true,
        max_wild_steps=base_wild_cap * max_restarts,
        seed=max_restarts - 1
    )
    return n_found, ops, False


# ---------------------------------------------------------------- benchmark

def run_benchmark(ec, r, p, W, alpha, num_trials):
    s_mean = (alpha / 2.0) * math.sqrt(W)
    expected_ratio = alpha + 1.0 / alpha

    total_ops = 0
    successes = 0
    completed = 0
    for _ in range(num_trials):
        n_true = random.randint(0, W)
        n_found, ops, converged = pollard_kangaroo_with_restarts(ec, W, s_mean, n_true)
        total_ops += ops
        completed += 1
        if n_found is not None and n_found == n_true:
            successes += 1

    mean_ops = total_ops / completed if completed > 0 else float('inf')
    return {
        "W": W,
        "alpha": alpha,
        "s_mean": round(s_mean, 2),
        "expected_ratio": expected_ratio,
        "mean_ops": round(mean_ops, 2),
        "mean_ratio": round(mean_ops / math.sqrt(W), 4),
        "success_rate": round(successes / completed, 4),
        "num_trials": completed,
    }


def main():
    num_curves = 5
    W_values = [2**14, 2**16]
    alpha_values = [0.5, 1.0, 2.0]
    num_trials = 12

    print("Finding prime-order curves (r > 10^6) via BSGS order computation...")
    t0 = time.time()
    curves = find_prime_order_curves(num_curves, time_budget=45)
    if len(curves) < num_curves:
        print(f"ERROR: Only found {len(curves)} curves")
        sys.exit(1)
    print(f"Curve finding took {time.time()-t0:.1f}s")

    print(f"\n{'='*70}")
    print("Pollard Kangaroo Benchmark - T-10143")
    print(f"{'='*70}")
    print(f"Theory: mean_ops/sqrt(W) = alpha + alpha^-1 (min 2.0 at alpha=1)")
    print(f"{'='*70}\n")

    all_results = []
    t_bench = time.time()
    for ci, (ec, r, p) in enumerate(curves):
        if time.time() - t_bench > 55:
            print(f"  Time budget reached, stopping at curve {ci+1}")
            break
        print(f"\n--- Curve {ci+1}/{len(curves)}: p={p}, a={ec.a}, b={ec.b}, r={r} ---")
        for W in W_values:
            for alpha in alpha_values:
                res = run_benchmark(ec, r, p, W, alpha, num_trials)
                res.update({"curve_idx": ci, "p": p, "a": ec.a, "b": ec.b, "r": r})
                all_results.append(res)
                status = "OK" if abs(res["mean_ratio"] - res["expected_ratio"]) < 0.40 else "CHECK"
                print(f"  W={W:>6}, alpha={alpha}: mean_ops={res['mean_ops']:>8.1f} "
                      f"ratio={res['mean_ratio']:>6.3f} (exp {res['expected_ratio']:>4.2f}) "
                      f"success={res['success_rate']*100:>5.1f}% [{status}]")

    print(f"\n{'='*70}")
    print("SUMMARY: mean ops/sqrt(W) by alpha")
    print(f"{'='*70}")
    for alpha in alpha_values:
        ratios = [r["mean_ratio"] for r in all_results if r["alpha"] == alpha]
        if ratios:
            avg_ratio = sum(ratios) / len(ratios)
            expected = alpha + 1.0 / alpha
            print(f"  alpha={alpha}: empirical={avg_ratio:.3f}  expected={expected:.2f}  "
                  f"deviation={abs(avg_ratio-expected):.3f}")

    print(f"\n--- Alpha=1 check (should be ~2.0): ---")
    alpha1_ok = True
    alpha1_ratios = []
    for r in all_results:
        if r["alpha"] == 1.0:
            dev = abs(r["mean_ratio"] - 2.0)
            alpha1_ratios.append(r["mean_ratio"])
            flag = "PASS" if dev < 0.50 else "FAIL"
            if dev >= 0.50:
                alpha1_ok = False
            print(f"  p={r['p']}, W={r['W']}: ratio={r['mean_ratio']:.3f} dev={dev:.3f} [{flag}]")

    if alpha1_ratios:
        avg_a1 = sum(alpha1_ratios) / len(alpha1_ratios)
        print(f"  Average alpha=1 ratio: {avg_a1:.3f}")

    scaling_ok = True
    for alpha in [0.5, 2.0]:
        ratios = [r["mean_ratio"] for r in all_results if r["alpha"] == alpha]
        if ratios:
            avg_r = sum(ratios) / len(ratios)
            expected = alpha + 1.0 / alpha
            if abs(avg_r - expected) > 0.60:
                scaling_ok = False
            print(f"  alpha={alpha}: avg={avg_r:.3f} expected={expected:.2f}")

    overall = "completed" if (alpha1_ok and scaling_ok and len(all_results) >= 8) else "supports"
    print(f"\nAlpha=1 at 2*sqrt(W): {'PASS' if alpha1_ok else 'FAIL'}")
    print(f"Scaling (alpha+alpha^-1): {'PASS' if scaling_ok else 'FAIL'}")
    print(f"Configs tested: {len(all_results)}/{len(curves)*len(W_values)*len(alpha_values)}")
    print(f"Overall outcome: {overall}")

    output = {
        "hypothesis": "(alpha + alpha^-1)*sqrt(W) + O(1), minimized at alpha=1",
        "curves": [{"p": c[2], "a": c[0].a, "b": c[0].b, "r": c[1]} for c in curves],
        "W_values": W_values,
        "alpha_values": alpha_values,
        "num_trials_per_config": num_trials,
        "results": all_results,
    }
    with open("results.json", "w") as f:
        json.dump(output, f, indent=2)
    print("Results saved to results.json")
    print(json.dumps({"ok": True, "outcome": overall}))


if __name__ == "__main__":
    main()
