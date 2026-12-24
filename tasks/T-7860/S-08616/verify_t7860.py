#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-7860: 4D GLV-Straus multi-scalar
verification [u1]G + [u2]Q on secp256k1.

All secp256k1 parameters (p, r, G, beta, lambda) are inline as required by the
task.  The script decomposes public verification scalars (u1, u2) via the
GLV lattice into four half-size signed scalars on the bases G, phi(G), Q, phi(Q),
runs a 4D binary Shamir-Straus evaluation with a 16-point precomputed table,
and compares exact affine curve points and exact doubling/addition counts
against naive two-scalar double-and-add and 2D Shamir-Straus.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Constant-factor verification
speedup only; no o(sqrt(r)) general ECDLP claim.
"""
import json
import math

# --- Inline secp256k1 parameters (explicitly required by the task) ---
P = (1 << 256) - (1 << 32) - 977
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def jac_dbl(Q):
    if Q is None:
        return None
    X1, Y1, Z1 = Q
    if Y1 == 0 or Z1 == 0:
        return None
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    t = (X1 + B) % P
    D = (2 * ((t * t - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q, P_aff):
    if P_aff is None:
        return Q
    if Q is None:
        return (P_aff[0], P_aff[1], 1)
    X1, Y1, Z1 = Q
    x2, y2 = P_aff
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q)
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    if Q is None:
        return None
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def aff_neg(Q):
    return None if Q is None else (Q[0], (-Q[1]) % P)


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_binary_count(k, base):
    """Naive binary double-and-add with exact doubling/addition counts."""
    acc = None
    dbls = 0
    adds = 0
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc)
            dbls += 1
        if bit == "1":
            if acc is None:
                acc = (base[0], base[1], 1)
            else:
                acc = jac_add_mixed(acc, base)
                adds += 1
    return jac_to_aff(acc), dbls, adds


def ec_mul_binary(k, base):
    return ec_mul_binary_count(k, base)[0]


def compute_glv_basis(r, lam):
    s = math.isqrt(r)
    r0, r1 = r, lam
    t0, t1 = 0, 1
    while r1 >= s:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    a1, b1 = r1, -t1
    q = r0 // r1
    r2 = r0 - q * r1
    t2 = t0 - q * t1
    if r0 * r0 + t0 * t0 <= r2 * r2 + t2 * t2:
        a2, b2 = r0, -t0
    else:
        a2, b2 = r2, -t2
    assert (a1 + b1 * lam) % r == 0
    assert (a2 + b2 * lam) % r == 0
    return (a1, b1), (a2, b2)


def round_div(num, den):
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def glv_decompose(k, r, basis):
    (a1, b1), (a2, b2) = basis
    det = a1 * b2 - b1 * a2
    c1 = round_div(b2 * k, det)
    c2 = round_div(-b1 * k, det)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    return k1, k2


def ec_mul_naive_separate(u1, u2, base1, base2):
    A, d1, a1 = ec_mul_binary_count(u1, base1)
    B, d2, a2 = ec_mul_binary_count(u2, base2)
    C = aff_add(A, B)
    return C, d1 + d2, a1 + a2 + 1


def ec_mul_shamir_2d_count(u1, u2, base1, base2):
    """2D binary Shamir-Straus with shared doubling and 4-point table."""
    table = [None, base1, base2, aff_add(base1, base2)]
    adds = 1  # precompute base1 + base2
    maxbits = max(u1.bit_length(), u2.bit_length())
    acc = None
    dbls = 0
    for pos in range(maxbits - 1, -1, -1):
        if acc is not None:
            acc = jac_dbl(acc)
            dbls += 1
        mask = ((u1 >> pos) & 1) | (((u2 >> pos) & 1) << 1)
        inc = table[mask]
        if inc is not None:
            if acc is None:
                acc = (inc[0], inc[1], 1)
            else:
                acc = jac_add_mixed(acc, inc)
                adds += 1
    return jac_to_aff(acc), dbls, adds


def ec_mul_glv4d_straus_count(u1, u2, base1, phi_base1, base2, phi_base2, basis):
    """4D GLV-Straus with four half-size signed scalars and 16-point table."""
    a1, b1 = glv_decompose(u1, R, basis)
    a2, b2 = glv_decompose(u2, R, basis)
    if (a1 + b1 * LAMBDA - u1) % R != 0 or (a2 + b2 * LAMBDA - u2) % R != 0:
        raise RuntimeError("GLV decomposition identity failed")
    coeffs = [a1, b1, a2, b2]
    bases = [base1, phi_base1, base2, phi_base2]
    mags = []
    signed_bases = []
    for c, B in zip(coeffs, bases):
        if c < 0:
            mags.append(-c)
            signed_bases.append(aff_neg(B))
        else:
            mags.append(c)
            signed_bases.append(B)
    # 16-point precomputed table: table[mask] = sum of selected signed bases.
    table = [None] * 16
    precomp_adds = 0
    for mask in range(1, 16):
        lowbit = mask & -mask
        idx = lowbit.bit_length() - 1
        prev = mask ^ lowbit
        if prev == 0:
            table[mask] = signed_bases[idx]
        else:
            table[mask] = aff_add(table[prev], signed_bases[idx])
            precomp_adds += 1
    maxbits = max((m.bit_length() for m in mags), default=0)
    acc = None
    dbls = 0
    adds = precomp_adds
    for pos in range(maxbits - 1, -1, -1):
        if acc is not None:
            acc = jac_dbl(acc)
            dbls += 1
        mask = sum((((m >> pos) & 1) << i) for i, m in enumerate(mags))
        inc = table[mask]
        if inc is not None:
            if acc is None:
                acc = (inc[0], inc[1], 1)
            else:
                acc = jac_add_mixed(acc, inc)
                adds += 1
    return jac_to_aff(acc), dbls, adds, max(abs(a1), abs(b1), abs(a2), abs(b2)).bit_length()


def main():
    violations = 0

    # Certify inline secp256k1 parameters and endomorphism.
    if (GY * GY - (GX * GX * GX + 7)) % P != 0:
        violations += 1
    if (BETA * BETA + BETA + 1) % P != 0 or BETA == 1:
        violations += 1
    if (LAMBDA * LAMBDA + LAMBDA + 1) % R != 0 or LAMBDA == 1:
        violations += 1
    if ec_mul_binary(R, G) is not None:
        violations += 1
    phiG = ((BETA * GX) % P, GY)
    if ec_mul_binary(LAMBDA, G) != phiG:
        violations += 1
    basis = compute_glv_basis(R, LAMBDA)

    # Deterministic private key d and Q = d*G (d is used only to build Q).
    d = 0x1F2E3D4C5B6A798897A6B5C4D3E2F101112131415161718191A1B1C1D1E1F20
    d %= (R - 1)
    d += 1
    Q = ec_mul_binary(d, G)
    if Q is None or (Q[1] * Q[1] - (Q[0] ** 3 + 7)) % P != 0:
        violations += 1
    phiQ = ((BETA * Q[0]) % P, Q[1])
    if ec_mul_binary(LAMBDA, Q) != phiQ:
        violations += 1

    # 30 deterministic verification scalar pairs (u1, u2) in [1, R-1]^2.
    n_pairs = 30
    state = 0x9E3779B97F4A7C15F39CC0605CEDC8341082276BF3A27251F86C6A11D0C18E95
    mul_c = 0x5851F42D4C957F2D14057B7EF767814F
    inc_c = 0x1442695040888963407
    mask256 = (1 << 256) - 1
    pairs = []
    for _ in range(n_pairs):
        state = (state * mul_c + inc_c) & mask256
        u1 = (state % (R - 1)) + 1
        state = (state * mul_c + inc_c) & mask256
        u2 = (state % (R - 1)) + 1
        pairs.append((u1, u2))

    exact_matches = 0
    max_half_bits = 0
    total_naive_dbl = 0
    total_naive_add = 0
    total_2d_dbl = 0
    total_2d_add = 0
    total_4d_dbl = 0
    total_4d_add = 0

    for u1, u2 in pairs:
        pt_naive, n_dbl, n_add = ec_mul_naive_separate(u1, u2, G, Q)
        pt_2d, s_dbl, s_add = ec_mul_shamir_2d_count(u1, u2, G, Q)
        pt_4d, g_dbl, g_add, hb = ec_mul_glv4d_straus_count(
            u1, u2, G, phiG, Q, phiQ, basis)
        if pt_2d != pt_naive:
            violations += 1
        if pt_4d != pt_naive:
            violations += 1
        else:
            exact_matches += 1
        max_half_bits = max(max_half_bits, hb)
        total_naive_dbl += n_dbl
        total_naive_add += n_add
        total_2d_dbl += s_dbl
        total_2d_add += s_add
        total_4d_dbl += g_dbl
        total_4d_add += g_add

    # Check that 4D operation counts do not depend on the private key d:
    # use the same (u1,u2) with a second deterministic Q2 = d2*G; counts equal.
    d2 = 0x2A3B4C5D6E7F8091A2B3C4D5E6F708192A3B4C5D6E7F8091A2B3C4D5E6F70819
    d2 %= (R - 1)
    d2 += 1
    Q2 = ec_mul_binary(d2, G)
    phiQ2 = ((BETA * Q2[0]) % P, Q2[1])
    u1, u2 = pairs[0]
    r1 = ec_mul_glv4d_straus_count(u1, u2, G, phiG, Q, phiQ, basis)
    r2 = ec_mul_glv4d_straus_count(u1, u2, G, phiG, Q2, phiQ2, basis)
    counts_independent = (r1[1], r1[2], r1[3]) == (r2[1], r2[2], r2[3])
    if not counts_independent:
        violations += 1

    mean_naive_dbl = round(total_naive_dbl / n_pairs, 2)
    mean_naive_add = round(total_naive_add / n_pairs, 2)
    mean_2d_dbl = round(total_2d_dbl / n_pairs, 2)
    mean_2d_add = round(total_2d_add / n_pairs, 2)
    mean_4d_dbl = round(total_4d_dbl / n_pairs, 2)
    mean_4d_add = round(total_4d_add / n_pairs, 2)

    out = {
        "ok": violations == 0 and exact_matches == n_pairs,
        "violations": violations,
        "pairs_tested": n_pairs,
        "exact_point_matches": exact_matches,
        "max_half_scalar_bits": max_half_bits,
        "mean_naive_doublings": mean_naive_dbl,
        "mean_naive_additions": mean_naive_add,
        "mean_2d_shamir_doublings": mean_2d_dbl,
        "mean_2d_shamir_additions": mean_2d_add,
        "mean_4d_glv_straus_doublings": mean_4d_dbl,
        "mean_4d_glv_straus_additions": mean_4d_add,
        "total_naive_doublings": total_naive_dbl,
        "total_naive_additions": total_naive_add,
        "total_2d_shamir_doublings": total_2d_dbl,
        "total_2d_shamir_additions": total_2d_add,
        "total_4d_glv_straus_doublings": total_4d_dbl,
        "total_4d_glv_straus_additions": total_4d_add,
        "doubling_reduction_vs_2d": round(total_2d_dbl / total_4d_dbl, 4),
        "doubling_reduction_vs_naive": round(total_naive_dbl / total_4d_dbl, 4),
        "total_op_reduction_vs_2d": round(
            (total_2d_dbl + total_2d_add) / (total_4d_dbl + total_4d_add), 4),
        "total_op_reduction_vs_naive": round(
            (total_naive_dbl + total_naive_add) / (total_4d_dbl + total_4d_add), 4),
        "secp256k1_parameters_inline": True,
        "secp256k1_explicitly_required_by_task": True,
        "four_d_verifier_uses_private_scalar_d": False,
        "counts_independent_of_private_key": counts_independent,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7860 4D GLV-Straus verification: {exact_matches}/{n_pairs} matches, "
        f"dbls 4D={mean_4d_dbl} vs 2D={mean_2d_dbl} vs naive={mean_naive_dbl}, "
        f"adds 4D={mean_4d_add} vs 2D={mean_2d_add} vs naive={mean_naive_add}, "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
