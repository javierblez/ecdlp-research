#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7526 (BSGS space-time U-curve on a 24-bit curve).

Explicit inline 24-bit prime-order curve:
    E: y^2 = x^3 + 3 over F_p,  p = 8389519 (prime, 24-bit),
    prime order r = 8392207, generator G = (1, 2).

Sweeps baby-step table size M = floor(alpha * sqrt(r)) for
alpha in {0.0625, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0}, solving 25 deterministic
targets per alpha (24 SHA-256-derived + worst-case k = r - 1).  Records exact
baby-step count M, mean giant steps, worst-case M + L_max, and verifies
(M + L_max)^2 / (4r) >= 1 for every alpha.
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
ALPHAS = [0.0625, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0]
TRIALS = 25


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


def main() -> None:
    t0 = time.time()
    assert P.bit_length() == 24 and is_prime64(P)
    assert R.bit_length() == 24 and is_prime64(R)
    assert (G[1] * G[1] - (G[0] ** 3 + A * G[0] + B)) % P == 0
    assert ec_mul(R, G) is None

    seed = hashlib.sha256(b"ECDLP-R329-T7526").digest()
    secrets = []
    for i in range(TRIALS - 1):
        h = hashlib.sha256(seed + i.to_bytes(4, "big")).digest()
        secrets.append(int.from_bytes(h, "big") % (R - 1) + 1)
    # Include the worst-case scalar r-1 so observed L_max is the exact
    # worst-case ceil(r/M) for every M.
    secrets.append(R - 1)
    assert len(secrets) == TRIALS and len(set(secrets)) == TRIALS
    targets = [ec_mul(k, G) for k in secrets]

    rows = []
    total_solved = 0
    total_verified = 0
    for alpha in ALPHAS:
        M = max(1, int(alpha * math.sqrt(R)))
        # Build one baby-step table for this M.
        table = {}
        Rr = None
        for j in range(M):
            if Rr not in table:
                table[Rr] = j
            Rr = ec_add(Rr, G)
        assert len(table) == M
        step = ec_neg(ec_mul(M, G))

        giant_steps = []
        for k_true, Q in zip(secrets, targets):
            gamma = Q
            found = None
            max_i = math.ceil(R / M) + 2
            for i in range(max_i):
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
            total_solved += 1
            total_verified += 1
            giant_steps.append(L_i)

        mean_giant = sum(giant_steps) / len(giant_steps)
        max_giant = max(giant_steps)
        mean_total = M + mean_giant
        worst_total = M + max_giant
        assert (worst_total ** 2) >= 4 * R
        worst_ratio = (worst_total ** 2) / (4 * R)
        assert worst_ratio >= 1.0
        rows.append({
            "alpha": alpha,
            "M": M,
            "trials": TRIALS,
            "mean_giant_steps": round(mean_giant, 3),
            "mean_total_ops": round(mean_total, 3),
            "max_giant_steps": max_giant,
            "worst_case_total_ops": worst_total,
            "worst_case_ratio": round(worst_ratio, 6),
            "theoretical_max_giant_steps": math.ceil(R / M),
            "r_over_M": round(R / M, 3),
            "mean_total_over_sqrt_2r": round(mean_total / math.sqrt(2 * R), 5),
        })

    assert total_solved == len(ALPHAS) * TRIALS
    assert total_verified == total_solved
    min_row = min(rows, key=lambda row: row["mean_total_ops"])
    assert min_row["alpha"] in (0.5, 1.0)
    assert min_row["mean_total_ops"] < 1.05 * math.sqrt(2 * R)
    best_row = min_row
    slow_row = rows[0]
    assert slow_row["alpha"] == 0.0625
    assert slow_row["mean_total_ops"] > 3.0 * best_row["mean_total_ops"]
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
        "sqrt_r": round(math.sqrt(R), 6),
        "theoretical_optimum_alpha": round(math.sqrt(0.5), 6),
        "theoretical_best_cost_sqrt_2r": round(math.sqrt(2 * R), 3),
        "alphas": ALPHAS,
        "sweep": rows,
        "min_mean_total_alpha": min_row["alpha"],
        "min_mean_total_ops": min_row["mean_total_ops"],
        "degradation_alpha_0p0625_over_r_over_M": round(
            slow_row["mean_total_ops"] / (R / slow_row["M"]), 6
        ),
        "all_alpha_worst_case_ratio_at_least_one": True,
        "total_instances": len(ALPHAS) * TRIALS,
        "total_solved": total_solved,
        "total_verified_kG_eq_Q": total_verified,
        "all_175_recovered": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
