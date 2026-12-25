#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-9026:
Amortized m-query BSGS optimal table size M = floor(sqrt(m * r / 2)) and
sqrt(m) per-query speedup on an explicit 20-bit prime-order curve.

Curve: E/F_p : y^2 = x^3 + 3
  p = 1050151 (prime, p = 3 mod 4)
  r = 1052179 (prime, in [5e5, 2e6], Hasse-unique, unreduced [r]G = O and [r-1]G = -G)
  G = (1, 2) on E(F_p).

For each m in {1, 4, 16, 64}, sets shared baby-step table size
M = floor(sqrt(m * r / 2)), runs 20 seeded batches of m independent random
targets Q_i = [k_i]G (k_i in [0, r - 1]), verifies 100% exact Q_i = [k_i]G
recovery, and compares empirical amortized ops per target
  (M + sum_{i=1}^m T_i) / m
against theoretical sqrt(2 * r / m) (within [0.90, 1.10]) and speedup at
m = 64 vs m = 1 (>= 7.0x).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + runtime on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9026
P = 1050151
B_COEFF = 3
R = 1052179
G = (1, 2)
M_VALUES = (1, 4, 16, 64)
N_BATCHES = 20


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + B_COEFF)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(pt1, pt2):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """Strictly unreduced binary double-and-add scalar mul (no k %= R)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        k = -k
        pt = ec_neg(pt)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def build_baby_table(M, base_pt):
    """Build baby-step table {j*G: j for j in 0..M-1} and return (table, neg_MG)."""
    table = {}
    cur = None
    for j in range(M):
        table[cur] = j
        cur = ec_add(cur, base_pt)
    # After loop, cur == [M]G
    neg_MG = ec_neg(cur)
    return table, neg_MG


def bsgs_giant_solve(Q, table, M, neg_MG):
    """Find k in [0, R-1] with [k]G = Q using shared baby table; returns (k, giant_steps)."""
    max_giant = (R + M - 1) // M
    gamma = Q
    for i in range(max_giant + 1):
        j = table.get(gamma)
        if j is not None:
            return i * M + j, i
        gamma = ec_add(gamma, neg_MG)
    return None, max_giant + 1


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify explicit 20-bit prime-order curve E/F_p : y^2 = x^3 + 3
    p_prime = is_prime_trial(P)
    r_prime = is_prime_trial(R)
    r_in_range = (500_000 <= R <= 2_000_000)
    disc_nz = (27 * B_COEFF * B_COEFF) % P != 0
    hasse_h = math.isqrt(4 * P)
    hasse_unique = (P + 1 - hasse_h <= R <= P + 1 + hasse_h) and (2 * R > P + 1 + hasse_h)
    g_on_curve = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_neg = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    curve_ok = (
        p_prime and r_prime and r_in_range and disc_nz
        and hasse_unique and g_on_curve and rG_O and rm1G_neg
    )
    if not curve_ok:
        violations += 1

    out = {
        "task": "T-9026",
        "seed": SEED,
        "p": P,
        "b": B_COEFF,
        "r": R,
        "curve_ok": curve_ok,
        "r_in_range_ok": r_in_range,
        "hasse_unique_ok": hasse_unique,
        "unreduced_rG_O_ok": rG_O,
        "unreduced_rm1G_neg_ok": rm1G_neg,
        "batches_per_m": N_BATCHES,
        "all_ratios_within_10pct_ok": True,
        "all_recoveries_exact_ok": True,
        "no_general_ecdlp_security_claim": True,
    }

    print(
        "| m | M=floor(sqrt(m*r/2)) | Batches | Solves | Exact | Mean amortized ops/target | Theory sqrt(2r/m) | Ratio emp/th | Speedup vs m=1 | Pass [0.90,1.10] |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )

    rng = random.Random(SEED)
    total_solves = 0
    total_exact = 0
    amortized_by_m = {}

    for m in M_VALUES:
        M = math.isqrt((m * R) // 2)
        theory = math.sqrt((2.0 * R) / m)
        # Build shared baby-step table once for this M (exact algebraic table is identical across batches)
        # Also verify M*G via unreduced scalar mul
        table, neg_MG = build_baby_table(M, G)
        if ec_neg(neg_MG) != ec_mul_unreduced(M, G) or len(table) != M:
            violations += 1

        batch_amortized = []
        m_exact = 0
        m_solves = N_BATCHES * m
        total_giant_steps = 0

        for _ in range(N_BATCHES):
            giant_sum = 0
            for _ in range(m):
                k_true = rng.randrange(0, R)
                Q = ec_mul_unreduced(k_true, G)
                k_rec, g_steps = bsgs_giant_solve(Q, table, M, neg_MG)
                giant_sum += g_steps
                if k_rec == k_true and ec_mul_unreduced(k_rec, G) == Q:
                    m_exact += 1
                else:
                    violations += 1
            total_giant_steps += giant_sum
            batch_amortized.append((M + giant_sum) / m)

        mean_amort = sum(batch_amortized) / N_BATCHES
        ratio = mean_amort / theory
        ratio_ok = (0.90 <= ratio <= 1.10)
        exact_ok = (m_exact == m_solves)
        if not ratio_ok:
            out["all_ratios_within_10pct_ok"] = False
            violations += 1
        if not exact_ok:
            out["all_recoveries_exact_ok"] = False
            violations += 1

        amortized_by_m[m] = mean_amort
        total_solves += m_solves
        total_exact += m_exact
        speedup_vs_1 = amortized_by_m[1] / mean_amort

        out.update({
            f"m{m}_M": M,
            f"m{m}_solves": m_solves,
            f"m{m}_exact": m_exact,
            f"m{m}_mean_giant_per_target": round(total_giant_steps / m_solves, 4),
            f"m{m}_mean_amortized_ops": round(mean_amort, 4),
            f"m{m}_theory_sqrt_2r_over_m": round(theory, 4),
            f"m{m}_emp_over_theory": round(ratio, 4),
            f"m{m}_speedup_vs_m1": round(speedup_vs_1, 4),
            f"m{m}_ratio_ok": ratio_ok,
        })
        print(
            f"| {m} | {M} | {N_BATCHES} | {m_solves} | {m_exact}/{m_solves} | "
            f"{mean_amort:.2f} | {theory:.2f} | {ratio:.4f} | {speedup_vs_1:.3f}x | {ratio_ok} |",
            file=sys.stderr,
        )

    speedup_m64 = amortized_by_m[1] / amortized_by_m[64]
    speedup_m64_ge_7_ok = (speedup_m64 >= 7.0)
    if not speedup_m64_ge_7_ok:
        violations += 1

    ok = (
        violations == 0
        and curve_ok
        and out["all_ratios_within_10pct_ok"]
        and out["all_recoveries_exact_ok"]
        and speedup_m64_ge_7_ok
        and total_exact == total_solves
    )

    out.update({
        "total_solves": total_solves,
        "total_exact": total_exact,
        "speedup_m64_vs_m1": round(speedup_m64, 4),
        "speedup_m64_ge_7_ok": speedup_m64_ge_7_ok,
        "hypothesis_verdict": "verified" if ok else "falsified",
        "violations": violations,
        "ok": ok,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9026 in {elapsed:.3f}s; solves={total_exact}/{total_solves}, "
        f"speedup(m=64 vs m=1)={speedup_m64:.3f}x (>=7.0x), verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
