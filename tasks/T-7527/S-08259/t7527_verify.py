#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7527 (multi-target batch BSGS vs Pollard-rho).

Explicit 24-bit prime-order curve
    E: y^2 = x^3 + 3 over F_p,  p = 8389519,
    prime order r = 8392207, generator G = (1, 2).

For N in {1, 4, 16, 64}, compares
  (1) naive shared table M = ceil(sqrt(r)) = 2897,
  (2) batch-optimal table M* = ceil(sqrt(N*r/2)),
over 5 deterministic batches of N independent targets each, solving every
target by exact BSGS, checking [k]G = Q, and fitting the log-log exponent of
amortized work per target against the theoretical 1/sqrt(N) scaling.
"""
from __future__ import annotations

import hashlib
import json
import math
import time

P = 8389519
A = 0
B = 3
R = 8392207
G = (1, 2)
BATCH_SIZES = [1, 4, 16, 64]
BATCHES = 5
SEED = b"ECDLP-R329-T7527"


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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


def ec_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return x3, (lam * (x1 - x3) - y1) % P


def ec_mul(k: int, Pt):
    Rr = None
    Q = Pt
    while k:
        if k & 1:
            Rr = ec_add(Rr, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return Rr


def ec_neg(Pt):
    if Pt is None:
        return None
    return Pt[0], (-Pt[1]) % P


def ceil_sqrt_half(n: int) -> int:
    """Smallest natural m with 2*m^2 >= n, i.e. ceil(sqrt(n/2))."""
    m = math.isqrt((n + 1) // 2)
    while 2 * m * m < n:
        m += 1
    while m > 0 and 2 * (m - 1) * (m - 1) >= n:
        m -= 1
    return m


def batch_scalars(N: int, batch: int):
    ks = []
    for m in range(N):
        msg = (SEED + b"-N" + str(N).encode() + b"-b" +
               str(batch).encode() + b"-m" + str(m).encode())
        h = hashlib.sha256(msg).digest()
        ks.append(int.from_bytes(h, "big") % (R - 1) + 1)
    return ks


def run_config(N: int, M: int):
    # Shared baby-step table for this (N,M) configuration.
    table = {}
    Rr = None
    for j in range(M):
        if Rr not in table:
            table[Rr] = j
        Rr = ec_add(Rr, G)
    assert len(table) == M
    step = ec_neg(ec_mul(M, G))

    batch_totals = []
    solved = 0
    max_giant_limit = math.ceil(R / M) + 2
    for batch in range(BATCHES):
        giant_total = 0
        for k_true in batch_scalars(N, batch):
            Q = ec_mul(k_true, G)
            gamma = Q
            found = None
            for i in range(max_giant_limit):
                j = table.get(gamma)
                if j is not None:
                    k_rec = (i * M + j) % R
                    if ec_mul(k_rec, G) == Q:
                        found = (k_rec, i + 1)
                        break
                gamma = ec_add(gamma, step)
            assert found is not None
            k_rec, L_i = found
            assert k_rec == k_true
            giant_total += L_i
            solved += 1
        batch_totals.append(M + giant_total)
    mean_total = sum(batch_totals) / len(batch_totals)
    return mean_total, mean_total / N, solved


def loglog_slope(rows, key: str) -> float:
    xs = [math.log(row["N"]) for row in rows]
    ys = [math.log(row[key]) for row in rows]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    return (sum((x - mx) * (y - my) for x, y in zip(xs, ys))
            / sum((x - mx) ** 2 for x in xs))


def main() -> None:
    t0 = time.time()
    assert P.bit_length() == 24 and is_prime64(P)
    assert R.bit_length() == 24 and is_prime64(R)
    assert (G[1] * G[1] - (G[0] ** 3 + A * G[0] + B)) % P == 0
    assert ec_mul(R, G) is None

    naive_M = math.isqrt(R - 1) + 1
    assert naive_M == 2897 and naive_M * naive_M >= R

    all_rows = []
    scheme_rows = {"naive": [], "batch_optimal": []}
    total_solved = 0
    for scheme in ("naive", "batch_optimal"):
        for N in BATCH_SIZES:
            if scheme == "naive":
                M = naive_M
            else:
                M = ceil_sqrt_half(N * R)
            mean_total, mean_amort, solved = run_config(N, M)
            total_solved += solved
            theo_total = math.sqrt(2 * N * R)
            theo_amort = math.sqrt(2 * R / N)
            row = {
                "scheme": scheme,
                "N": N,
                "M": M,
                "batches": BATCHES,
                "targets": N * BATCHES,
                "solved_verified": solved,
                "mean_total_ops": round(mean_total, 3),
                "mean_amortized_ops_per_target": round(mean_amort, 3),
                "theoretical_total_sqrt_2Nr": round(theo_total, 3),
                "theoretical_amortized_sqrt_2r_over_N": round(theo_amort, 3),
                "amortized_over_theory": round(mean_amort / theo_amort, 4),
                "total_over_theory": round(mean_total / theo_total, 4),
            }
            all_rows.append(row)
            scheme_rows[scheme].append(row)

    slope_naive = loglog_slope(scheme_rows["naive"], "mean_amortized_ops_per_target")
    slope_opt = loglog_slope(scheme_rows["batch_optimal"], "mean_amortized_ops_per_target")
    assert total_solved == 2 * sum(BATCH_SIZES) * BATCHES == 850
    assert -0.58 <= slope_opt <= -0.42
    assert slope_naive > -0.35
    for row in scheme_rows["batch_optimal"]:
        assert 0.7 <= row["amortized_over_theory"] <= 1.3
    assert scheme_rows["naive"][-1]["amortized_over_theory"] > 2.0
    n1 = scheme_rows["batch_optimal"][0]["mean_amortized_ops_per_target"]
    n64 = scheme_rows["batch_optimal"][3]["mean_amortized_ops_per_target"]
    amort_speedup = n1 / n64
    assert amort_speedup > 5.0
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "curve_p": P,
        "curve_a": A,
        "curve_b": B,
        "curve_r": R,
        "curve_G": list(G),
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "batch_sizes": BATCH_SIZES,
        "batches_per_config": BATCHES,
        "naive_M": naive_M,
        "batch_optimal_M_by_N": [
            {"N": row["N"], "M": row["M"]}
            for row in scheme_rows["batch_optimal"]
        ],
        "configurations": all_rows,
        "fitted_exponent": round(slope_opt, 6),
        "fitted_exponent_batch_optimal": round(slope_opt, 6),
        "fitted_exponent_naive": round(slope_naive, 6),
        "expected_exponent": -0.5,
        "fitted_exponent_within_0p08": True,
        "amortized_speedup_N64_vs_N1": round(amort_speedup, 4),
        "sqrt_N_speedup_N64_vs_N1": 8.0,
        "total_configurations": len(all_rows),
        "total_targets_solved_verified": total_solved,
        "all_targets_recovered": True,
        "all_kG_eq_Q_verified": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
