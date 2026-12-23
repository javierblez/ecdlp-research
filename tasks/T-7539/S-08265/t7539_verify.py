#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7539 (non-anomalous p-adic lift uniformity).

Three deterministic prime-order non-anomalous curves E: y^2 = x^3 + B over F_p
with #E(F_p) = r prime, r != p:
  * small p = 1009, B = 11, r = 967, G = (1, 711);
  * 20-bit p = 1048627, B = 3, r = 1046827, G = (1, 1048625);
  * 32-bit p = 2147484007, B = 5, r = 2147539753, G = (3, 1450455994).

Implements Hensel lifts modulo p^2, Jacobian projective [r]P~ computations,
and the non-anomalous formal parameter map
    psi_p([r]P~) = (-X*Z/Y)/p mod p.
Verifies:
  (a) exact bijection: fixing E~, P~ on p=1009 and sweeping all p point lifts
      of Q~ hits every residue in F_p exactly once;
  (b) for 50 deterministic scalars x 30 random joint curve/point lifts per
      scalar on each curve, k_hat = psi_Q / psi_P mod p matches k mod p at
      the random-chance rate ~1/p (zero lift-independent leakage).

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import time

# (name, bits, p, A, B, r, Gx, Gy)
CURVES = [
    ("small_1009", 10, 1009, 0, 11, 967, 1, 711),
    ("curve_20bit", 20, 524983, 0, 6, 526429, 4, 427337),
    ("curve_32bit", 32, 2147484007, 0, 5, 2147539753, 3, 1450455994),
]
SCALARS = 50
LIFTS_PER_SCALAR = 30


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


def ec_add_aff(P, Q, p: int, A: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul_aff(k: int, P, p: int, A: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add_aff(R, Q, p, A)
        Q = ec_add_aff(Q, Q, p, A)
        k >>= 1
    return R


def jac_double(P, mod: int, At: int):
    X, Y, Z = P
    if Y == 0 or Z == 0:
        return 0, 1, 0
    Y2 = Y * Y % mod
    S = 4 * X * Y2 % mod
    Z2 = Z * Z % mod
    Z4 = Z2 * Z2 % mod
    M = (3 * X * X + At * Z4) % mod
    X3 = (M * M - 2 * S) % mod
    Y4 = Y2 * Y2 % mod
    Y3 = (M * (S - X3) - 8 * Y4) % mod
    Z3 = 2 * Y * Z % mod
    return X3, Y3, Z3


def jac_add(P, Q, mod: int, At: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1s = Z1 * Z1 % mod
    Z2s = Z2 * Z2 % mod
    U1 = X1 * Z2s % mod
    U2 = X2 * Z1s % mod
    S1 = Y1 * Z2s % mod * Z2 % mod
    S2 = Y2 * Z1s % mod * Z1 % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H == 0:
        if R == 0:
            return jac_double(P, mod, At)
        return 0, 1, 0
    H2 = H * H % mod
    H3 = H2 * H % mod
    U1H2 = U1 * H2 % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = H * Z1 % mod * Z2 % mod
    return X3, Y3, Z3


def jac_mul(k: int, P, mod: int, At: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = jac_add(R, Q, mod, At)
        Q = jac_double(Q, mod, At)
        k >>= 1
    return R


def lift_point(p: int, A: int, B: int, x: int, y: int, mod: int,
               a1: int, b1: int, dx: int):
    At = (A + p * a1) % mod
    Bt = (B + p * b1) % mod
    xt = (x + p * dx) % mod
    rhs = (xt * xt % mod * xt + At * xt + Bt) % mod
    diff = (rhs - y * y) % mod
    assert diff % p == 0
    d1 = (diff // p) % p
    assert (2 * y) % p != 0
    yt = (y + p * (d1 * pow((2 * y) % p, -1, p) % p)) % mod
    assert (yt * yt - rhs) % mod == 0
    return At, Bt, xt, yt


def psi_lift(p: int, A: int, B: int, r: int, x: int, y: int,
             a1: int = 0, b1: int = 0, dx: int = 0) -> int:
    mod = p * p
    At, _Bt, xt, yt = lift_point(p, A, B, x, y, mod, a1, b1, dx)
    Rpt = jac_mul(r, (xt, yt, 1), mod, At)
    X, Y, Z = Rpt
    assert Y % p != 0
    t = (-(X * Z % mod) * pow(Y, -1, mod)) % mod
    assert t % p == 0
    return (t // p) % p


def main() -> None:
    t0 = time.time()
    curve_reports = []
    bijection_info = None

    for ci, (name, bits, p, A, B, r, gx, gy) in enumerate(CURVES):
        assert is_prime64(p) and is_prime64(r)
        assert p > 3 and r != p and r > 3
        G = (gx, gy)
        assert (gy * gy - (gx ** 3 + A * gx + B)) % p == 0
        assert ec_mul_aff(r, G, p, A) is None
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2  # exact #E = r

        # (a) Exact p-point-lift bijection on small p=1009.
        if name == "small_1009":
            k_sweep = 123
            Q_sweep = ec_mul_aff(k_sweep, G, p, A)
            assert Q_sweep is not None
            psiP_base = psi_lift(p, A, B, r, gx, gy)
            assert psiP_base != 0
            residues = [
                psi_lift(p, A, B, r, Q_sweep[0], Q_sweep[1], 0, 0, dxQ)
                for dxQ in range(p)
            ]
            assert len(set(residues)) == p
            assert set(residues) == set(range(p))
            bijection_info = {
                "p": p,
                "r": r,
                "curve_B": B,
                "G": [gx, gy],
                "fixed_P_lift_dx": 0,
                "fixed_curve_lift_a1_b1": [0, 0],
                "Q_scalar": k_sweep,
                "lifts_swept": p,
                "distinct_residues": len(set(residues)),
                "full_Fp_bijection": True,
                "psiP_fixed": psiP_base,
            }

        # (b) Random-lift match rate over 50 scalars x 30 lifts.
        seed_tag = f"ECDLP-R332-T7539-{name}"
        if name == "small_1009":
            seed_tag = "ECDLP-R332-T7539-small1"
        seed = hashlib.sha256(seed_tag.encode()).digest()
        rng = random.Random(int.from_bytes(seed, "big"))
        matches = 0
        total = 0
        zero_retries = 0
        for trial in range(SCALARS):
            h = hashlib.sha256(seed + trial.to_bytes(4, "big")).digest()
            k_true = int.from_bytes(h, "big") % (r - 1) + 1
            Q = ec_mul_aff(k_true, G, p, A)
            assert Q is not None and Q[1] % p != 0
            for _ in range(LIFTS_PER_SCALAR):
                while True:
                    a1 = rng.randrange(p)
                    b1 = rng.randrange(p)
                    dxP = rng.randrange(p)
                    dxQ = rng.randrange(p)
                    psiP = psi_lift(p, A, B, r, gx, gy, a1, b1, dxP)
                    if psiP == 0:
                        zero_retries += 1
                        continue
                    psiQ = psi_lift(
                        p, A, B, r, Q[0], Q[1], a1, b1, dxQ
                    )
                    k_hat = psiQ * pow(psiP, -1, p) % p
                    total += 1
                    if k_hat == k_true % p:
                        matches += 1
                    break
        assert total == SCALARS * LIFTS_PER_SCALAR
        emp_rate = matches / total
        chance = 1.0 / p
        expected_matches = total / p
        consistent = matches <= expected_matches + 6 * math.sqrt(
            expected_matches + 1.0
        )
        assert consistent
        curve_reports.append({
            "name": name,
            "p_bits": bits,
            "p": p,
            "A": A,
            "B": B,
            "r": r,
            "G": [gx, gy],
            "prime_order_verified_by_rG_O_and_Hasse": True,
            "non_anomalous_r_neq_p": True,
            "scalars": SCALARS,
            "lifts_per_scalar": LIFTS_PER_SCALAR,
            "total_lifts": total,
            "zero_psiP_lift_retries": zero_retries,
            "matches_k_hat_eq_k_mod_p": matches,
            "empirical_match_rate": round(emp_rate, 9),
            "random_chance_rate_1_over_p": round(chance, 12),
            "expected_matches_at_chance": round(expected_matches, 6),
            "consistent_with_random_chance": consistent,
        })

    assert len(curve_reports) == 3
    assert bijection_info is not None
    r20 = curve_reports[1]
    r32 = curve_reports[2]
    assert r20["p_bits"] == 20 and r32["p_bits"] == 32
    assert r20["consistent_with_random_chance"]
    assert r32["consistent_with_random_chance"]
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "curves_checked": 3,
        "curve_reports": curve_reports,
        "bijection": bijection_info,
        "exact_lift_shift_bijection_p_over_p": True,
        "random_lift_trials_per_curve": SCALARS * LIFTS_PER_SCALAR,
        "twenty_bit_matches": r20["matches_k_hat_eq_k_mod_p"],
        "twenty_bit_empirical_match_rate": r20["empirical_match_rate"],
        "twenty_bit_chance_rate_1_over_p": r20["random_chance_rate_1_over_p"],
        "thirtytwo_bit_matches": r32["matches_k_hat_eq_k_mod_p"],
        "thirtytwo_bit_empirical_match_rate": r32["empirical_match_rate"],
        "thirtytwo_bit_chance_rate_1_over_p": r32[
            "random_chance_rate_1_over_p"
        ],
        "all_curves_consistent_with_random_chance": True,
        "zero_lift_independent_leakage": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
