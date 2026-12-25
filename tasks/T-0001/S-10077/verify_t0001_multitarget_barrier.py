#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0001 (Multi-Target Batch BSGS
Reduction & Kuhn-Struik-Yun Omega(sqrt(m*r)) Amortization Barrier on General
Non-CM Prime-Order Elliptic Curves).
"""

import json
import math
import random
import sys
import time

SEED = 100012
BIT_SIZES = (14, 16, 18, 20)
BATCH_SIZES = (1, 4, 16, 64)
TRIALS_PER_M = {1: 20, 4: 10, 16: 5, 64: 3}


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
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


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int):
    """Unreduced binary double-and-add scalar multiplication (NO k %= r)."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def sqrt_mod_p(val: int, p: int):
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(val, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(val, q, p), pow(val, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def j_inv(a: int, b: int, p: int) -> int:
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if den == 0:
        return -1
    return (1728 * 4 * pow(a, 3, p) * pow(den, -1, p)) % p


def find_point(a: int, b: int, p: int, x0: int = 1):
    x = x0
    while True:
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod_p(rhs, p)
        if y is not None and y != 0:
            return (x, y)
        x += 1


def bsgs_hasse_order(P, a: int, p: int):
    bound = 2 * math.isqrt(p) + 2
    low = p + 1 - bound
    high = p + 1 + bound
    m = math.isqrt(high - low + 1) + 1
    table = {}
    Q = None
    for j in range(m):
        if Q not in table:
            table[Q] = j
        Q = ec_add(Q, P, a, p)
    step = ec_mul(m, P, a, p)
    cur = ec_mul(low, P, a, p)
    cands = []
    for i in range(m + 2):
        nc = ec_neg(cur, p)
        if nc in table:
            N = low + i * m + table[nc]
            if low <= N <= high:
                cands.append(N)
        cur = ec_add(cur, step, a, p)
    return sorted(set(cands))


def generate_general_non_cm_curve(k: int):
    """Find smallest prime p > 2^k and smallest (a=1, b>=1) with j not in {0, 1728}
    such that E/F_p : y^2 = x^3 + x + b has certified prime order r (h=1)."""
    p = (1 << k) + 1
    while not is_prime(p):
        p += 2
    a = 1
    for b in range(1, 500):
        j = j_inv(a, b, p)
        if j in (-1, 0, 1728 % p):
            continue
        P = find_point(a, b, p, 1)
        cands = bsgs_hasse_order(P, a, p)
        if len(cands) == 1 and is_prime(cands[0]) and cands[0] != p:
            r = cands[0]
            # Hasse uniqueness: prime r > 4*sqrt(p), non-anomalous (r != p), unreduced [r]P = O
            assert r != p
            assert r * r > 16 * p
            assert ec_mul(r, P, a, p) is None
            assert P is not None
            return {"k": k, "p": p, "a": a, "b": b, "j": j, "r": r, "P": P}
    raise RuntimeError(f"Failed to generate general non-CM prime-order curve for k={k}")


def run_shared_bsgs(P, targets, a: int, p: int, r: int, M: int):
    """Run exact shared-table BSGS with table width M across all targets.
    Returns (recovered_list, table_ops, giant_ops)."""
    table = {}
    cur = None
    table_ops = 0
    for b_idx in range(M):
        table[cur] = b_idx
        if b_idx + 1 < M:
            cur = ec_add(cur, P, a, p)
            table_ops += 1
    step = ec_neg(ec_mul(M, P, a, p), p)
    K = (r + M - 1) // M
    giant_ops = 0
    recovered = []
    for Q in targets:
        cur = Q
        found = None
        for q_idx in range(K):
            if cur in table:
                found = q_idx * M + table[cur]
                break
            cur = ec_add(cur, step, a, p)
            giant_ops += 1
        recovered.append(found)
    return recovered, table_ops, giant_ops


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    total_solves = 0
    exact_verified_solves = 0
    bound_checks = 0
    bound_passed = 0

    flat = {}
    log_rs = []
    log_m1_ops = []
    amort_slopes = []

    for k in BIT_SIZES:
        curve = generate_general_non_cm_curve(k)
        p, a, b_coeff, r, P = curve["p"], curve["a"], curve["b"], curve["r"], curve["P"]
        flat[f"k{k}_p"] = p
        flat[f"k{k}_b"] = b_coeff
        flat[f"k{k}_j"] = curve["j"]
        flat[f"k{k}_r"] = r

        log_ms = []
        log_amort = []

        for m in BATCH_SIZES:
            # Optimal Kuhn-Struik table width M* = ceil(sqrt(m*r/2))
            M = max(1, math.isqrt((m * r + 1) // 2))
            # Check exact Lean-proved integer average-case barrier for (r, m, M):
            # 8 * m * r^3 <= (2 * (r * M + m * S) + m * r)^2
            q_full, rem = divmod(r, M)
            S_exact = M * q_full * (q_full - 1) // 2 + rem * q_full
            lhs_bar = 8 * m * (r**3)
            rhs_bar = (2 * (r * M + m * S_exact) + m * r) ** 2
            bound_checks += 1
            if lhs_bar <= rhs_bar:
                bound_passed += 1
            else:
                violations += 1

            n_trials = TRIALS_PER_M[m]
            tot_ops_sum = 0
            for _ in range(n_trials):
                ks = [rng.randrange(1, r) for _ in range(m)]
                Qs = [ec_mul(ki, P, a, p) for ki in ks]
                recs, t_ops, g_ops = run_shared_bsgs(P, Qs, a, p, r, M)
                tot_ops_sum += t_ops + g_ops
                for ki, Qi, kr in zip(ks, Qs, recs):
                    total_solves += 1
                    if kr == ki and ec_mul(kr, P, a, p) == Qi:
                        exact_verified_solves += 1
                    else:
                        violations += 1

            mean_total = tot_ops_sum / n_trials
            mean_amort = mean_total / m
            th_ks = math.sqrt(2.0 * m * r)
            ratio_ks = mean_total / th_ks

            flat[f"k{k}_m{m}_M"] = M
            flat[f"k{k}_m{m}_mean_total_ops"] = round(mean_total, 2)
            flat[f"k{k}_m{m}_mean_amort_ops"] = round(mean_amort, 2)
            flat[f"k{k}_m{m}_ratio_sqrt_2mr"] = round(ratio_ks, 4)

            if m == 1:
                log_rs.append(math.log(r))
                log_m1_ops.append(math.log(mean_total))
            log_ms.append(math.log(m))
            log_amort.append(math.log(mean_amort))

        am_slope = linreg_slope(log_ms, log_amort)
        amort_slopes.append(am_slope)
        flat[f"k{k}_amort_slope_vs_m"] = round(am_slope, 4)
        print(
            f"[k={k}] p={p} b={b_coeff} j={curve['j']} r={r} | "
            f"m=1:{flat[f'k{k}_m1_ratio_sqrt_2mr']}x m=4:{flat[f'k{k}_m4_ratio_sqrt_2mr']}x "
            f"m=16:{flat[f'k{k}_m16_ratio_sqrt_2mr']}x m=64:{flat[f'k{k}_m64_ratio_sqrt_2mr']}x | "
            f"amort_slope={am_slope:.4f}",
            file=sys.stderr,
        )

    slope_r = linreg_slope(log_rs, log_m1_ops)
    mean_amort_slope = sum(amort_slopes) / len(amort_slopes)
    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t0001_mt] solves={exact_verified_solves}/{total_solves} "
        f"barriers={bound_passed}/{bound_checks} slope_r={slope_r:.4f} "
        f"mean_amort_slope={mean_amort_slope:.4f} elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-0001",
        "seed": SEED,
        "curves_tested": len(BIT_SIZES),
        "total_solves": total_solves,
        "exact_verified_solves": exact_verified_solves,
        "exact_barrier_checks": bound_checks,
        "exact_barrier_passed": bound_passed,
        "loglog_slope_single_target_vs_r": round(slope_r, 4),
        "mean_amortized_slope_vs_m": round(mean_amort_slope, 4),
        "violations": violations,
        "ok": (
            violations == 0
            and exact_verified_solves == total_solves
            and bound_passed == bound_checks
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
