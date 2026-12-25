#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8820:
Balanced Babai-rounding GLV decomposition bound max(|k1|, |k2|) < 2^128
and normalized norm distribution max(|k1|, |k2|) / sqrt(n) on secp256k1.

Verifies:
  1. Exact secp256k1 parameters (p, n, G, beta, lam):
     - lam^2 + lam + 1 == 0 (mod n) and beta^2 + beta + 1 == 0 (mod p);
     - G on curve, unreduced [n]G == O and [n-1]G == -G, phi(G) == [lam]G.
  2. Half-extended Euclidean algorithm (half-EEA) on (n, lam) computing the
     short GLV lattice basis (v1, v2) with v1, v2 in ker((x,y) -> x + lam*y mod n)
     and |det(v1, v2)| == n.
  3. Exact analytical worst-case upper bounds on max(|k1|, |k2|) / sqrt(n)
     for both Babai nearest-plane rounding (<= 0.631286 < 0.65) and Babai
     coordinate rounding-off (<= 0.635385 < 0.65).
  4. Exact integer Babai nearest-plane rounding (and coordinate rounding-off)
     across 10,000 seeded random scalars k in [1, n-1] plus 4 boundary scalars
     {1, n-1, lam, lam^2 mod n}:
     - 100% congruence check k == k1 + k2*lam (mod n);
     - 100% check max(|k1|, |k2|) < 2^128;
     - Exact EC spot check [k]G == [k1]G + [k2]phi(G) on all 4 boundary scalars
       plus 20 random scalars;
     - Full summary statistics (min, mean, median, p99, max of max(|k1|,|k2|)/sqrt(n)
       and max bit-length / bit savings).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP complexity or cryptographic security claim.
"""
import json
import math
import random
import sys
import time

SEED = 8820
NUM_RANDOM = 10000
EC_SPOT_CHECKS = 20

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


def on_secp(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % SECP_P == 0


def jac_dbl(X, Y, Z):
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = (X * X) % SECP_P
    B = (Y * Y) % SECP_P
    C = (B * B) % SECP_P
    D = (2 * ((X + B) * (X + B) - A - C)) % SECP_P
    E = (3 * A) % SECP_P
    F = (E * E) % SECP_P
    X3 = (F - 2 * D) % SECP_P
    Y3 = (E * (D - X3) - 8 * C) % SECP_P
    Z3 = (2 * Y * Z) % SECP_P
    return (X3, Y3, Z3)


def jac_madd(X, Y, Z, x2, y2):
    if Z == 0:
        return (x2, y2, 1)
    Z2 = (Z * Z) % SECP_P
    U2 = (x2 * Z2) % SECP_P
    S2 = (y2 * Z % SECP_P) * Z2 % SECP_P
    H = (U2 - X) % SECP_P
    r = (2 * (S2 - Y)) % SECP_P
    if H == 0:
        if r == 0:
            return jac_dbl(X, Y, Z)
        return (0, 1, 0)
    HH = (H * H) % SECP_P
    I = (4 * HH) % SECP_P
    J = (H * I) % SECP_P
    V = (X * I) % SECP_P
    X3 = (r * r - J - 2 * V) % SECP_P
    Y3 = (r * (V - X3) - 2 * Y * J) % SECP_P
    Z3 = ((Z + H) * (Z + H) - Z2 - HH) % SECP_P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    inv = pow(Z, -1, SECP_P)
    inv2 = (inv * inv) % SECP_P
    inv3 = (inv2 * inv) % SECP_P
    return ((X * inv2) % SECP_P, (Y * inv3) % SECP_P)


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % SECP_P, -1, SECP_P) % SECP_P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % SECP_P, -1, SECP_P) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def scalar_mul_unreduced(k, pt):
    """Unreduced binary double-and-add scalar multiplication (handles signed k)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = (pt[0], (-pt[1]) % SECP_P)
        k = -k
    X, Y, Z = pt[0], pt[1], 1
    for bit in bin(k)[3:]:
        X, Y, Z = jac_dbl(X, Y, Z)
        if bit == "1":
            X, Y, Z = jac_madd(X, Y, Z, pt[0], pt[1])
    return jac_to_aff((X, Y, Z))


def half_eea_glv_basis(n, lam):
    """Compute the short GLV lattice basis (v1, v2) of ker((x,y) -> x + lam*y mod n)
    via the half-extended Euclidean algorithm."""
    r0, r1 = n, lam
    t0, t1 = 0, 1
    sqrt_n = math.isqrt(n)
    rows = [(r0, t0), (r1, t1)]
    while r1 >= sqrt_n:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
        rows.append((r1, t1))
    q = r0 // r1
    rows.append((r0 - q * r1, t0 - q * t1))

    rm, tm = rows[-3]
    rm1, tm1 = rows[-2]
    rm2, tm2 = rows[-1]
    v1 = (rm1, -tm1)
    cand_a = (rm, -tm)
    cand_b = (rm2, -tm2)
    v2 = cand_a if (cand_a[0] ** 2 + cand_a[1] ** 2) <= (cand_b[0] ** 2 + cand_b[1] ** 2) else cand_b
    return v1, v2


def round_div_exact(num, den):
    """Exact integer round-to-nearest for rational num / den (den != 0)."""
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def babai_nearest_plane(k, v1, v2, det, v1_norm2):
    """Exact-integer Babai nearest-plane rounding on ordered basis (v1, v2)."""
    c2 = round_div_exact(-v1[1] * k, det)
    wx = k - c2 * v2[0]
    wy = -c2 * v2[1]
    c1 = round_div_exact(wx * v1[0] + wy * v1[1], v1_norm2)
    return wx - c1 * v1[0], wy - c1 * v1[1]


def babai_coord_round(k, v1, v2, det):
    """Exact-integer Babai coordinate rounding-off (standard HMV GLV)."""
    c1 = round_div_exact(v2[1] * k, det)
    c2 = round_div_exact(-v1[1] * k, det)
    return k - c1 * v1[0] - c2 * v2[0], -c1 * v1[1] - c2 * v2[1]


def summarize(ratios, max_bits_list, lt128_count):
    ratios_s = sorted(ratios)
    n = len(ratios_s)
    p99_idx = int(0.99 * n) - 1
    med = 0.5 * (ratios_s[n // 2 - 1] + ratios_s[n // 2]) if n % 2 == 0 else ratios_s[n // 2]
    return {
        "lt128": lt128_count,
        "min": round(ratios_s[0], 6),
        "mean": round(sum(ratios_s) / n, 6),
        "median": round(med, 6),
        "p99": round(ratios_s[p99_idx], 6),
        "max": round(ratios_s[-1], 6),
        "max_bits": max(max_bits_list),
        "mean_bits": round(sum(max_bits_list) / n, 3),
    }


def main():
    t0 = time.perf_counter()
    violations = 0

    lam_eq_ok = ((SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_N == 0)
    beta_eq_ok = ((SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0)
    g_on_ok = on_secp(SECP_G)
    nG_ok = (
        scalar_mul_unreduced(SECP_N, SECP_G) is None
        and scalar_mul_unreduced(SECP_N - 1, SECP_G) == (SECP_G[0], (-SECP_G[1]) % SECP_P)
    )
    phiG = ((SECP_BETA * SECP_G[0]) % SECP_P, SECP_G[1])
    phiG_eq_lamG_ok = (scalar_mul_unreduced(SECP_LAM, SECP_G) == phiG)
    if not (lam_eq_ok and beta_eq_ok and g_on_ok and nG_ok and phiG_eq_lamG_ok):
        violations += 1

    v1, v2 = half_eea_glv_basis(SECP_N, SECP_LAM)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    v1_norm2 = v1[0] * v1[0] + v1[1] * v1[1]
    basis_ok = (
        (v1[0] + SECP_LAM * v1[1]) % SECP_N == 0
        and (v2[0] + SECP_LAM * v2[1]) % SECP_N == 0
        and abs(det) == SECP_N
    )
    if not basis_ok:
        violations += 1

    # Exact analytical worst-case max(|k1|, |k2|) / sqrt(n)
    sqrt_n_f = math.sqrt(SECP_N)
    mu = (v2[0] * v1[0] + v2[1] * v1[1]) / v1_norm2
    v2s_x = v2[0] - mu * v1[0]
    v2s_y = v2[1] - mu * v1[1]
    np_analytic_sup = max(
        0.5 * (abs(v1[0]) + abs(v2s_x)) / sqrt_n_f,
        0.5 * (abs(v1[1]) + abs(v2s_y)) / sqrt_n_f,
    )
    cr_analytic_sup = max(
        0.5 * (abs(v1[0]) + abs(v2[0])) / sqrt_n_f,
        0.5 * (abs(v1[1]) + abs(v2[1])) / sqrt_n_f,
    )

    # Boundary scalars
    boundaries = [1, SECP_N - 1, SECP_LAM, (SECP_LAM * SECP_LAM) % SECP_N]
    boundary_np_ok = 0
    boundary_cr_ok = 0
    boundary_ec_ok = 0
    for k in boundaries:
        k1_np, k2_np = babai_nearest_plane(k, v1, v2, det, v1_norm2)
        k1_cr, k2_cr = babai_coord_round(k, v1, v2, det)
        if (k1_np + k2_np * SECP_LAM - k) % SECP_N == 0 and max(abs(k1_np), abs(k2_np)) < (1 << 128):
            boundary_np_ok += 1
        else:
            violations += 1
        if (k1_cr + k2_cr * SECP_LAM - k) % SECP_N == 0 and max(abs(k1_cr), abs(k2_cr)) < (1 << 128):
            boundary_cr_ok += 1
        else:
            violations += 1
        lhs = scalar_mul_unreduced(k, SECP_G)
        rhs = aff_add(scalar_mul_unreduced(k1_np, SECP_G), scalar_mul_unreduced(k2_np, phiG))
        if lhs == rhs:
            boundary_ec_ok += 1
        else:
            violations += 1

    # 10,000 uniformly random scalars in [1, n - 1]
    rng = random.Random(SEED)
    np_ratios = []
    np_bits = []
    np_lt128 = 0
    np_cong_ok = 0
    cr_ratios = []
    cr_bits = []
    cr_lt128 = 0
    cr_cong_ok = 0
    ec_spot_ok = 0

    for idx in range(NUM_RANDOM):
        k = rng.randrange(1, SECP_N)
        k1_np, k2_np = babai_nearest_plane(k, v1, v2, det, v1_norm2)
        if (k1_np + k2_np * SECP_LAM - k) % SECP_N == 0:
            np_cong_ok += 1
        else:
            violations += 1
        m_np = max(abs(k1_np), abs(k2_np))
        if m_np < (1 << 128):
            np_lt128 += 1
        np_ratios.append(m_np / sqrt_n_f)
        np_bits.append(m_np.bit_length())

        k1_cr, k2_cr = babai_coord_round(k, v1, v2, det)
        if (k1_cr + k2_cr * SECP_LAM - k) % SECP_N == 0:
            cr_cong_ok += 1
        else:
            violations += 1
        m_cr = max(abs(k1_cr), abs(k2_cr))
        if m_cr < (1 << 128):
            cr_lt128 += 1
        cr_ratios.append(m_cr / sqrt_n_f)
        cr_bits.append(m_cr.bit_length())

        if idx < EC_SPOT_CHECKS:
            lhs = scalar_mul_unreduced(k, SECP_G)
            rhs = aff_add(scalar_mul_unreduced(k1_np, SECP_G), scalar_mul_unreduced(k2_np, phiG))
            if lhs == rhs:
                ec_spot_ok += 1
            else:
                violations += 1

    np_stats = summarize(np_ratios, np_bits, np_lt128)
    cr_stats = summarize(cr_ratios, cr_bits, cr_lt128)

    bound_128_holds = (np_lt128 == NUM_RANDOM and boundary_np_ok == len(boundaries))
    p99_in_065_092 = (0.65 <= np_stats["p99"] <= 0.92)
    cr_p99_in_065_092 = (0.65 <= cr_stats["p99"] <= 0.92)
    hypothesis_holds = bound_128_holds and p99_in_065_092

    out = {
        "task": "T-8820",
        "seed": SEED,
        "curve": "secp256k1",
        "lam_charpoly_ok": lam_eq_ok,
        "beta_charpoly_ok": beta_eq_ok,
        "g_on_curve_ok": g_on_ok,
        "unreduced_nG_ok": nG_ok,
        "phiG_eq_lamG_ok": phiG_eq_lamG_ok,
        "basis_ok": basis_ok,
        "v1_x_hex": hex(v1[0]),
        "v1_y_hex": hex(v1[1]),
        "v2_x_hex": hex(v2[0]),
        "v2_y_hex": hex(v2[1]),
        "random_trials": NUM_RANDOM,
        "boundary_trials": len(boundaries),
        "boundary_np_ok": boundary_np_ok,
        "boundary_cr_ok": boundary_cr_ok,
        "boundary_ec_ok": boundary_ec_ok,
        "ec_random_spot_ok": ec_spot_ok,
        "np_congruence_ok": np_cong_ok,
        "np_lt_2_128_count": np_stats["lt128"],
        "np_min_ratio": np_stats["min"],
        "np_mean_ratio": np_stats["mean"],
        "np_median_ratio": np_stats["median"],
        "np_p99_ratio": np_stats["p99"],
        "np_max_ratio": np_stats["max"],
        "np_analytic_sup_ratio": round(np_analytic_sup, 6),
        "np_max_bits": np_stats["max_bits"],
        "np_mean_bits": np_stats["mean_bits"],
        "cr_congruence_ok": cr_cong_ok,
        "cr_lt_2_128_count": cr_stats["lt128"],
        "cr_p99_ratio": cr_stats["p99"],
        "cr_max_ratio": cr_stats["max"],
        "cr_analytic_sup_ratio": round(cr_analytic_sup, 6),
        "subclaim_lt128_holds": bound_128_holds,
        "subclaim_np_p99_in_065_092": p99_in_065_092,
        "subclaim_cr_p99_in_065_092": cr_p99_in_065_092,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and np_cong_ok == NUM_RANDOM
            and cr_cong_ok == NUM_RANDOM
            and boundary_ec_ok == len(boundaries)
            and ec_spot_ok == EC_SPOT_CHECKS
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8820 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
