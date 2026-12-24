#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8286 (ECDLP.R363.H2):
w-NAF odd-multiple precomputation chain and non-adjacency density bound on NIST P-256.

Verifies over NIST P-256 (secp256r1, y^2 = x^3 - 3x + b mod p, prime order n):
  1. G on NIST P-256, genuinely unreduced [n]G = O, and [n - 1]G = -G;
  2. Odd-multiple precomputation table oddMult(G, 2G, j) == [2j + 1]G for all
     j in 0 .. 2^(w - 2) - 1 (w = 4 and w = 5), and negations -[2j + 1]G;
  3. Across 200 deterministic full-range scalars in [1, n - 1] for both w = 4
     and w = 5:
       - w-NAF scalar multiplication matches unreduced binary double-and-add
         exact affine coordinates (200/200 for w = 4 and 200/200 for w = 5);
       - Block-packing density bound (m - 1)*w + 1 <= L and w*m <= L + w - 1
         holds on 200/200 scalars for both w = 4 and w = 5;
       - Empirical average nonzero density tracks 1/(w + 1) (0.2000 for w = 4,
         0.1667 for w = 5).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import hashlib
import json

# NIST P-256 (secp256r1, FIPS 186-4)
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

NUM_SCALARS = 200


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def jac_from_aff(pt):
    if pt is None:
        return (1, 1, 0)
    return (pt[0], pt[1], 1)


def jac_to_aff(J):
    X, Y, Z = J
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    zinv2 = (zinv * zinv) % P
    zinv3 = (zinv2 * zinv) % P
    return ((X * zinv2) % P, (Y * zinv3) % P)


def jac_dbl(J):
    """Fast a = -3 Jacobian doubling (3M + 4S)."""
    X1, Y1, Z1 = J
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    Z1_2 = (Z1 * Z1) % P
    delta = Z1_2
    gamma = (Y1 * Y1) % P
    beta = (X1 * gamma) % P
    alpha = (3 * (X1 - delta) * (X1 + delta)) % P
    X3 = (alpha * alpha - 8 * beta) % P
    Z3 = ((Y1 + Z1) * (Y1 + Z1) - gamma - delta) % P
    Y3 = (alpha * (4 * beta - X3) - 8 * gamma * gamma) % P
    return (X3, Y3, Z3)


def jac_add(J1, J2):
    """Complete-branch Jacobian point addition."""
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    Z1_2 = (Z1 * Z1) % P
    Z2_2 = (Z2 * Z2) % P
    U1 = (X1 * Z2_2) % P
    U2 = (X2 * Z1_2) % P
    S1 = (Y1 * Z2_2 % P * Z2) % P
    S2 = (Y2 * Z1_2 % P * Z1) % P
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    if H == 0:
        if R == 0:
            return jac_dbl(J1)
        return (1, 1, 0)
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (U1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P
    Z3 = (H * Z1 % P * Z2) % P
    return (X3, Y3, Z3)


def jac_add_mixed(J1, pt2):
    """Mixed Jacobian + affine addition (Z2 = 1)."""
    if pt2 is None:
        return J1
    X1, Y1, Z1 = J1
    X2, Y2 = pt2
    if Z1 == 0:
        return (X2, Y2, 1)
    Z1_2 = (Z1 * Z1) % P
    U2 = (X2 * Z1_2) % P
    S2 = (Y2 * Z1_2 % P * Z1) % P
    H = (U2 - X1) % P
    R = (S2 - Y1) % P
    if H == 0:
        if R == 0:
            return jac_dbl(J1)
        return (1, 1, 0)
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (X1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - Y1 * H3) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def scalar_mul_binary_unreduced(k: int, pt):
    """Unreduced binary double-and-add (NO k %= N)."""
    acc = (1, 1, 0)
    cur = jac_from_aff(pt)
    while k > 0:
        if k & 1:
            acc = jac_add(acc, cur)
        cur = jac_dbl(cur)
        k >>= 1
    return jac_to_aff(acc)


def wnaf_recode(k: int, w: int):
    H = 1 << (w - 1)
    mod = 2 * H
    cur = k
    digits = []
    while cur > 0:
        if cur & 1:
            r = cur % mod
            d = r if r < H else r - mod
            digits.append(d)
            cur = (cur - d) // 2
        else:
            digits.append(0)
            cur >>= 1
    return digits


def precompute_odd_multiples(pt, w: int):
    """Compute oddMult(P, 2P, j) = [2j + 1]P for j = 0 .. 2^(w - 2) - 1."""
    count = 1 << (w - 2)
    P_jac = jac_from_aff(pt)
    P2_jac = jac_dbl(P_jac)
    table = {}
    cur = P_jac
    for j in range(count):
        odd_val = 2 * j + 1
        aff = jac_to_aff(cur)
        table[odd_val] = aff
        table[-odd_val] = aff_neg(aff)
        if j + 1 < count:
            cur = jac_add(cur, P2_jac)
    return table


def scalar_mul_wnaf(digits, table):
    acc = (1, 1, 0)
    for d in reversed(digits):
        acc = jac_dbl(acc)
        if d != 0:
            acc = jac_add_mixed(acc, table[d])
    return jac_to_aff(acc)


def det_scalar_mod_n(idx: int) -> int:
    h = hashlib.sha256(f"T-8286:p256:scalar:{idx}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (N - 1))


def main():
    violations = 0
    G = (GX, GY)
    g_on = on_curve(G)
    ng_is_o = scalar_mul_binary_unreduced(N, G) is None
    nm1g_is_neg_g = scalar_mul_binary_unreduced(N - 1, G) == aff_neg(G)
    if not (g_on and ng_is_o and nm1g_is_neg_g):
        violations += 1

    # Verify oddMult precomputation chains for w = 4 (4 odd multiples) and w = 5 (8 odd multiples)
    table4 = precompute_odd_multiples(G, 4)
    table5 = precompute_odd_multiples(G, 5)
    precomp_w4_ok = 0
    for j in range(1 << 2):
        odd_val = 2 * j + 1
        ref = scalar_mul_binary_unreduced(odd_val, G)
        if table4[odd_val] == ref and table4[-odd_val] == aff_neg(ref) and on_curve(ref):
            precomp_w4_ok += 1
        else:
            violations += 1

    precomp_w5_ok = 0
    for j in range(1 << 3):
        odd_val = 2 * j + 1
        ref = scalar_mul_binary_unreduced(odd_val, G)
        if table5[odd_val] == ref and table5[-odd_val] == aff_neg(ref) and on_curve(ref):
            precomp_w5_ok += 1
        else:
            violations += 1

    scalars = [det_scalar_mod_n(i) for i in range(NUM_SCALARS)]

    w4_mul_ok = 0
    w5_mul_ok = 0
    w4_pack_ok = 0
    w5_pack_ok = 0
    w4_total_nz = 0
    w4_total_len = 0
    w5_total_nz = 0
    w5_total_len = 0

    for k in scalars:
        ref = scalar_mul_binary_unreduced(k, G)
        if ref is None or not on_curve(ref):
            violations += 1
            continue

        # w = 4
        d4 = wnaf_recode(k, 4)
        q4 = scalar_mul_wnaf(d4, table4)
        if q4 == ref:
            w4_mul_ok += 1
        else:
            violations += 1
        m4 = sum(1 for d in d4 if d != 0)
        L4 = len(d4)
        w4_total_nz += m4
        w4_total_len += L4
        if (m4 - 1) * 4 + 1 <= L4 and 4 * m4 <= L4 + 3:
            w4_pack_ok += 1
        else:
            violations += 1

        # w = 5
        d5 = wnaf_recode(k, 5)
        q5 = scalar_mul_wnaf(d5, table5)
        if q5 == ref:
            w5_mul_ok += 1
        else:
            violations += 1
        m5 = sum(1 for d in d5 if d != 0)
        L5 = len(d5)
        w5_total_nz += m5
        w5_total_len += L5
        if (m5 - 1) * 5 + 1 <= L5 and 5 * m5 <= L5 + 4:
            w5_pack_ok += 1
        else:
            violations += 1

    w4_density = round(w4_total_nz / w4_total_len, 6)
    w5_density = round(w5_total_nz / w5_total_len, 6)
    w4_density_close = abs(w4_density - 1.0 / 5.0) < 0.015
    w5_density_close = abs(w5_density - 1.0 / 6.0) < 0.015
    if not (w4_density_close and w5_density_close):
        violations += 1

    out = {
        "task_id": "T-8286",
        "theorem": "ECDLP.R363.H2",
        "curve": "NIST-P256",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "basepoint_on_curve": g_on,
        "basepoint_unreduced_nG_is_O": ng_is_o,
        "basepoint_nm1G_is_neg_G": nm1g_is_neg_g,
        "precomp_w4_ok": precomp_w4_ok,
        "precomp_w5_ok": precomp_w5_ok,
        "scalars_tested": NUM_SCALARS,
        "w4_mul_ok": w4_mul_ok,
        "w5_mul_ok": w5_mul_ok,
        "w4_packing_bound_ok": w4_pack_ok,
        "w5_packing_bound_ok": w5_pack_ok,
        "w4_total_nonzero": w4_total_nz,
        "w4_total_len": w4_total_len,
        "w4_avg_density": w4_density,
        "w4_theory_density": 0.2,
        "w4_density_within_tol": w4_density_close,
        "w5_total_nonzero": w5_total_nz,
        "w5_total_len": w5_total_len,
        "w5_avg_density": w5_density,
        "w5_theory_density": round(1.0 / 6.0, 6),
        "w5_density_within_tol": w5_density_close,
        "violations": violations,
        "ok": (
            violations == 0
            and precomp_w4_ok == 4
            and precomp_w5_ok == 8
            and w4_mul_ok == NUM_SCALARS
            and w5_mul_ok == NUM_SCALARS
            and w4_pack_ok == NUM_SCALARS
            and w5_pack_ok == NUM_SCALARS
        ),
    }
    print(
        f"T-8286 NIST P-256 w-NAF verifier: w=4 {w4_mul_ok}/{NUM_SCALARS} (density {w4_density:.6f} vs 0.200000), "
        f"w=5 {w5_mul_ok}/{NUM_SCALARS} (density {w5_density:.6f} vs 0.166667)."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
