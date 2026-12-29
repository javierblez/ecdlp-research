#!/usr/bin/env python3
"""
T-10225: Fruitless 2-cycle density and sqrt(2) collision speedup in
negation-map L-adding Pollard rho walks on E(F_p).

Pure-stdlib Python 3 verification script. Runs in under 90 seconds.

Hypothesis:
  (1) Raw negation-map L-adding walk enters fruitless 2-cycle at rate ~1/(2L)
      for L in {8,16,32} (|z|<=3 per cell, pooled rel err < 5%).
  (2) With doubling escape at L=32, ratio of mean collision steps
      (standard / escaped negation-map) over N=200 seeded trials per curve
      has pooled 95% CI containing sqrt(2) in [1.30, 1.52], 100% DL recovery.
"""

import json
import math
import random
import sys
import time


# ---------------- Elliptic curve arithmetic over F_p ----------------

def ec_add(p, P, Q, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        if y1 == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(p, P):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(p, n, P, a):
    R = None
    Q = P
    while n:
        if n & 1:
            R = ec_add(p, R, Q, a)
        Q = ec_add(p, Q, Q, a)
        n >>= 1
    return R


def canon(p, P):
    if P is None:
        return None
    x, y = P
    return (x, min(y, p - y))


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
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


def curve_order_fast(p, a, b):
    """#E(F_p) by counting points. Optimized for small p."""
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        S += 1
        Q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M = S
    c = pow(z, Q, p)
    t = pow(a, Q, p)
    R = pow(a, (Q + 1) // 2, p)
    while True:
        if t == 1:
            return R
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = pow(c, 1 << (M - i - 1), p)
        M = i
        c = b * b % p
        t = t * c % p
        R = R * b % p


def find_point(p, a, b, rng):
    for _ in range(500):
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None:
            return (x, y)
    return None


def find_curves(n_curves, rng):
    curves = []
    primes = [p for p in range(1009, 8010) if is_prime(p)]
    rng.shuffle(primes)
    for p in primes:
        for _ in range(50):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = curve_order_fast(p, a, b)
            if is_prime(r) and r > 3:
                P = find_point(p, a, b, rng)
                if P is not None and ec_mul(p, r, P, a) is None:
                    curves.append({"p": p, "a": a, "b": b, "r": r, "P": list(P)})
                    print(f"  curve: p={p} a={a} b={b} r={r}", file=sys.stderr)
                    break
        if len(curves) >= n_curves:
            break
    return curves


def make_step_points(p, a, b, r, P, Q, L, seed):
    """Generate L step points R_j = u_j*P + v_j*Q, seeded per trial."""
    trng = random.Random(seed)
    steps = []
    for j in range(L):
        while True:
            uj = trng.randrange(r)
            vj = trng.randrange(r)
            Rj = ec_add(p, ec_mul(p, uj, P, a), ec_mul(p, vj, Q, a), a)
            if Rj is not None:
                break
        steps.append((Rj[0], Rj[1], uj, vj))
    return steps


# ---------------- Walks ----------------

def walk_standard(p, a, b, r, P, Q, R_steps, seed, max_steps=1200):
    """Standard L-adding rho (no negation). Returns (steps, n) or (None, None)."""
    L = len(R_steps)
    X = P
    ac, bc = 1 % r, 0 % r
    visited = {X: (0, ac, bc)}
    steps = 0
    while steps < max_steps:
        steps += 1
        j = X[0] % L
        Rx, Ry, uj, vj = R_steps[j]
        X = ec_add(p, X, (Rx, Ry), a)
        if X is None:
            X = P
            ac, bc = 1 % r, 0 % r
            visited = {X: (0, ac, bc)}
            continue
        ac = (ac + uj) % r
        bc = (bc + vj) % r
        if X in visited:
            _, ap, bp = visited[X]
            db = (bp - bc) % r
            if db != 0:
                n = ((ac - ap) % r) * pow(db, r - 2, r) % r
                if ec_mul(p, n, P, a) == Q:
                    return steps, n
            continue
        visited[X] = (steps, ac, bc)
    return None, None


def walk_negation_raw(p, a, b, r, P, Q, R_steps, seed, max_steps=1200):
    """
    Raw negation-map walk. Counts 2-cycle CONDITION occurrences per step
    (not entries). Restarts when a 2-cycle is detected (X_{i+1} == X_{i-1})
    to avoid getting stuck counting every step inside a cycle.
    Returns (steps, n, cond_count, total_steps) or (None, None, cond_count, total_steps).
    """
    L = len(R_steps)
    X = P
    V = P
    ac, bc = 1 % r, 0 % r
    visited = {X: (0, ac, bc)}
    steps = 0
    cond_count = 0
    total_steps = 0
    x_minus_2 = None  # X_{i-2}
    x_minus_1 = None  # X_{i-1}
    while steps < max_steps:
        steps += 1
        total_steps += 1
        j = X[0] % L
        Rx, Ry, uj, vj = R_steps[j]
        W = ec_add(p, V, (Rx, Ry), a)
        # 2-cycle condition: y(W) > (p-1)/2 AND x(W) % L == j
        if W is not None and W[1] > (p - 1) // 2 and W[0] % L == j:
            cond_count += 1
        was_negated = W is not None and W[1] > (p - 1) // 2
        X = canon(p, W)
        if X is None:
            X = P
            V = P
            ac, bc = 1 % r, 0 % r
            visited = {X: (0, ac, bc)}
            x_minus_2 = None
            x_minus_1 = None
            continue
        if was_negated:
            ac = (-(ac + uj)) % r
            bc = (-(bc + vj)) % r
            V = ec_neg(p, ec_add(p, V, (Rx, Ry), a))
        else:
            ac = (ac + uj) % r
            bc = (bc + vj) % r
            V = ec_add(p, V, (Rx, Ry), a)
        # Detect 2-cycle: X_new == X_{i-2} (just completed X_{i-2} -> X_{i-1} -> X_{i-2})
        if x_minus_2 is not None and X == x_minus_2:
            # Restart walk to avoid being stuck in cycle
            X = P
            V = P
            ac, bc = 1 % r, 0 % r
            visited = {X: (0, ac, bc)}
            x_minus_2 = None
            x_minus_1 = None
            continue
        if X in visited:
            _, ap, bp = visited[X]
            db = (bp - bc) % r
            if db != 0:
                n = ((ac - ap) % r) * pow(db, r - 2, r) % r
                if ec_mul(p, n, P, a) == Q:
                    return steps, n, cond_count, total_steps
            sb = (bc + bp) % r
            if sb != 0:
                n = (-(ac + ap) % r) * pow(sb, r - 2, r) % r
                if ec_mul(p, n, P, a) == Q:
                    return steps, n, cond_count, total_steps
            continue
        visited[X] = (steps, ac, bc)
        x_minus_2 = x_minus_1
        x_minus_1 = X
    return None, None, cond_count, total_steps


def walk_negation_escape(p, a, b, r, P, Q, R_steps, seed, max_steps=1200):
    """Negation-map walk with doubling escape. Returns (steps, n) or (None, None)."""
    L = len(R_steps)
    X = P
    V = P
    ac, bc = 1 % r, 0 % r
    visited = {X: (0, ac, bc)}
    steps = 0
    prev_X = None
    while steps < max_steps:
        steps += 1
        j = X[0] % L
        Rx, Ry, uj, vj = R_steps[j]
        W = ec_add(p, V, (Rx, Ry), a)
        was_negated = W is not None and W[1] > (p - 1) // 2
        X_prop = canon(p, W)
        # Doubling escape: if proposed step returns to prev_X, double instead
        if prev_X is not None and X_prop == prev_X:
            W2 = ec_add(p, V, V, a)
            X = canon(p, W2)
            ac = (2 * ac) % r
            bc = (2 * bc) % r
            V = W2
        else:
            X = X_prop
            if was_negated:
                ac = (-(ac + uj)) % r
                bc = (-(bc + vj)) % r
                V = ec_neg(p, ec_add(p, V, (Rx, Ry), a))
            else:
                ac = (ac + uj) % r
                bc = (bc + vj) % r
                V = ec_add(p, V, (Rx, Ry), a)
        if X is None:
            X = P
            V = P
            ac, bc = 1 % r, 0 % r
            visited = {X: (0, ac, bc)}
            prev_X = None
            continue
        if X in visited:
            _, ap, bp = visited[X]
            db = (bp - bc) % r
            if db != 0:
                n = ((ac - ap) % r) * pow(db, r - 2, r) % r
                if ec_mul(p, n, P, a) == Q:
                    return steps, n
            sb = (bc + bp) % r
            if sb != 0:
                n = (-(ac + ap) % r) * pow(sb, r - 2, r) % r
                if ec_mul(p, n, P, a) == Q:
                    return steps, n
            continue
        visited[X] = (steps, ac, bc)
        prev_X = X
    return None, None


# ---------------- Statistics ----------------

def mean_ci(values):
    n = len(values)
    if n == 0:
        return 0.0, 0.0, 0.0, 0.0
    m = sum(values) / n
    if n == 1:
        return m, m, m, 0.0
    var = sum((v - m) ** 2 for v in values) / (n - 1)
    std = math.sqrt(var)
    se = std / math.sqrt(n)
    z = 1.959963984540054
    return m, m - z * se, m + z * se, std


def z_rate(emp, theory, n):
    if n == 0 or theory <= 0 or theory >= 1:
        return 0.0
    se = math.sqrt(theory * (1 - theory) / n)
    return (emp - theory) / se if se > 0 else 0.0


# ---------------- Main ----------------

def main():
    rng = random.Random(10225)
    SQRT2 = math.sqrt(2)
    t0 = time.time()

    print("T-10225: Finding prime-order curves...", file=sys.stderr)
    curves = find_curves(5, rng)
    if len(curves) < 5:
        print(f"ERROR: only found {len(curves)} curves", file=sys.stderr)
        sys.exit(1)
    print(f"  Found {len(curves)} curves in {time.time()-t0:.1f}s", file=sys.stderr)

    cycle_results = []
    collision_results = []
    rec_std = 0
    rec_esc = 0
    rec_total = 0

    for ci, curve in enumerate(curves):
        p = curve["p"]
        a = curve["a"]
        b = curve["b"]
        r = curve["r"]
        P = tuple(curve["P"])
        print(f"\nCurve {ci+1}/5: p={p} a={a} b={b} r={r}", file=sys.stderr)

        n_true = rng.randrange(1, r)
        Q = ec_mul(p, n_true, P, a)

        # ---- Part 1: 2-cycle density for L in {8, 16, 32} ----
        for L in (8, 16, 32):
            total_cond = 0
            total_steps = 0
            n_trials = 50 if L == 32 else 50
            for t in range(n_trials):
                seed = 100000 * ci + 1000 * L + t
                R_steps = make_step_points(p, a, b, r, P, Q, L, seed)
                _, _, cc, ts = walk_negation_raw(p, a, b, r, P, Q, R_steps, seed)
                total_cond += cc
                total_steps += ts
            if total_steps > 0:
                emp = total_cond / total_steps
                theory = 1.0 / (2 * L)
                z = z_rate(emp, theory, total_steps)
                cycle_results.append({
                    "curve": ci, "p": p, "a": a, "b": b, "r": r,
                    "L": L, "empirical_rate": emp, "theoretical_rate": theory,
                    "z_score": z, "n_checked": total_steps, "n_conditions": total_cond
                })
                print(f"  L={L}: rate={emp:.6f} theory={theory:.6f} z={z:.3f} "
                      f"({total_cond}/{total_steps})", file=sys.stderr)

        # ---- Part 2: Paired comparison L=32 ----
        L = 32
        n_trials = 200
        ratios = []
        for t in range(n_trials):
            seed = 200000 * ci + t
            R_steps = make_step_points(p, a, b, r, P, Q, L, seed)
            steps_std, n_std = walk_standard(p, a, b, r, P, Q, R_steps, seed)
            steps_esc, n_esc = walk_negation_escape(p, a, b, r, P, Q, R_steps, seed)
            rec_total += 2
            if n_std is not None:
                rec_std += 1
            if n_esc is not None:
                rec_esc += 1
            if steps_std is not None and steps_esc is not None and steps_esc > 0:
                ratios.append(steps_std / steps_esc)

        if ratios:
            m, cl, ch, sd = mean_ci(ratios)
            collision_results.append({
                "curve": ci, "p": p, "a": a, "b": b, "r": r,
                "n_trials": n_trials, "n_ratios": len(ratios),
                "mean_ratio": m, "ci_low": cl, "ci_high": ch, "std_ratio": sd,
                "sqrt2": SQRT2,
                "ci_contains_sqrt2": cl <= SQRT2 <= ch,
                "ci_in_band": cl >= 1.30 and ch <= 1.52,
            })
            print(f"  L=32 paired: ratio={m:.4f} CI=[{cl:.4f},{ch:.4f}] "
                  f"sqrt2_in={cl <= SQRT2 <= ch} band={cl >= 1.30 and ch <= 1.52} "
                  f"n={len(ratios)}", file=sys.stderr)

    # ---- Aggregates ----
    all_z = [c["z_score"] for c in cycle_results]
    max_abs_z = max(abs(z) for z in all_z) if all_z else 0
    all_cond = sum(c["n_conditions"] for c in cycle_results)
    all_steps = sum(c["n_checked"] for c in cycle_results)
    pooled_emp = all_cond / all_steps if all_steps > 0 else 0
    pooled_theory = sum(c["theoretical_rate"] * c["n_checked"] for c in cycle_results) / all_steps if all_steps > 0 else 0
    pooled_rel_err = abs(pooled_emp - pooled_theory) / pooled_theory if pooled_theory > 0 else 1

    pooled_ratio = sum(cr["mean_ratio"] for cr in collision_results) / len(collision_results) if collision_results else 0
    all_ci_sqrt2 = all(cr["ci_contains_sqrt2"] for cr in collision_results)
    all_ci_band = all(cr["ci_in_band"] for cr in collision_results)

    result = {
        "ok": True,
        "task": "T-10225",
        "runtime_s": round(time.time() - t0, 2),
        "curves": curves,
        "sqrt2": SQRT2,
        "part1_cycle_density": cycle_results,
        "part1_summary": {
            "n_cells": len(cycle_results),
            "max_abs_z": max_abs_z,
            "all_z_le_3": max_abs_z <= 3.0,
            "pooled_empirical_rate": pooled_emp,
            "pooled_theoretical_rate": pooled_theory,
            "pooled_relative_error": pooled_rel_err,
            "pooled_rel_err_lt_5pct": pooled_rel_err < 0.05,
        },
        "part2_collision_comparison": collision_results,
        "part2_summary": {
            "n_curves": len(collision_results),
            "pooled_mean_ratio": pooled_ratio,
            "all_ci_contains_sqrt2": all_ci_sqrt2,
            "all_ci_in_band": all_ci_band,
            "recovery_rate_standard": rec_std / rec_total if rec_total > 0 else 0,
            "recovery_rate_escaped": rec_esc / rec_total if rec_total > 0 else 0,
            "recovery_100pct_escaped": rec_esc / rec_total >= 1.0 if rec_total > 0 else False,
        },
        "hypothesis_supported": (
            max_abs_z <= 3.0
            and pooled_rel_err < 0.05
            and len(collision_results) > 0
            and all_ci_in_band
            and (rec_esc / rec_total >= 1.0 if rec_total > 0 else False)
        ),
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result))


if __name__ == "__main__":
    main()