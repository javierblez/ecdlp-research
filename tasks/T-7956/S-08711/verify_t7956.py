#!/usr/bin/env python3
"""Pure-stdlib deterministic NIST P-256 Jacobian a=-3 doubling & mixed-addition verifier (T-7956).

Implements exact NIST P-256 (secp256r1) parameters inline:
  p = 2^256 - 2^224 + 2^192 + 2^96 - 1
  a = -3 (mod p)
  b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  G = (Gx, Gy), prime order r

Implements and instruments exact field operation counters (M = field mul, S = field sqr, I = field inv):
  - a = -3 Jacobian doubling (EFD dbl-2001-b): exact 3M + 5S
  - General Jacobian addition (EFD add-1998-cmo-2): exact 12M + 4S
  - Mixed Jacobian-affine addition (EFD madd-2004-hmv): exact 8M + 3S
  - Affine Weierstrass doubling & addition: exact 2M + 2S + 1I (dbl) / 2M + 1S + 1I (add)

Verifies 100% agreement across 500 general additions, 500 mixed additions, 500 doublings,
30 full 256-bit scalar multiplications [k]G, [r]G = O, [r-1]G = -G, and edge cases.
Wall-clock timing is printed on stdout for comparison only and strictly excluded from ECDLP_RESULT_JSON.
"""

import hashlib
import json
import time

# ---------------------------------------------------------------------------
# NIST P-256 (secp256r1) exact parameters (FIPS 186-4 / SEC 2)
# ---------------------------------------------------------------------------
P = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
A = (-3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)


class FieldCounter:
    __slots__ = ("muls", "sqrs", "invs")

    def __init__(self):
        self.muls = 0
        self.sqrs = 0
        self.invs = 0

    def mul(self, x, y):
        self.muls += 1
        return (x * y) % P

    def sqr(self, x):
        self.sqrs += 1
        return (x * x) % P

    def inv(self, x):
        self.invs += 1
        return pow(x, -1, P)

    def reset(self):
        self.muls = 0
        self.sqrs = 0
        self.invs = 0


# ---------------------------------------------------------------------------
# Affine Weierstrass arithmetic on NIST P-256
# ---------------------------------------------------------------------------
def aff_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_dbl(pt, fc=None):
    if pt is None:
        return None
    x, y = pt
    if y == 0:
        return None
    if fc is None:
        lam = ((3 * x * x + A) * pow((2 * y) % P, -1, P)) % P
        x3 = (lam * lam - 2 * x) % P
        y3 = (lam * (x - x3) - y) % P
        return (x3, y3)
    # 2M + 2S + 1I (exact: x^2=S1, inv(2y)=I1, lam=(3x^2-3)*inv=M1, lam^2=S2, lam*(x-x3)=M2)
    xx = fc.sqr(x)
    num = (3 * xx - 3) % P
    inv2y = fc.inv((2 * y) % P)
    lam = fc.mul(num, inv2y)
    x3 = (fc.sqr(lam) - 2 * x) % P
    y3 = (fc.mul(lam, (x - x3) % P) - y) % P
    return (x3, y3)


def aff_add(P1, P2, fc=None):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 == y2:
            return aff_dbl(P1, fc)
        return None
    if fc is None:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        return (x3, y3)
    # 2M + 1S + 1I
    invdx = fc.inv((x2 - x1) % P)
    lam = fc.mul((y2 - y1) % P, invdx)
    x3 = (fc.sqr(lam) - x1 - x2) % P
    y3 = (fc.mul(lam, (x1 - x3) % P) - y1) % P
    return (x3, y3)


def aff_mul(k, pt, fc=None):
    if k == 0 or pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = aff_dbl(acc, fc)
        if bit == "1":
            acc = aff_add(acc, pt, fc) if acc is not None else pt
    return acc


# ---------------------------------------------------------------------------
# Jacobian coordinate arithmetic on NIST P-256 (a = -3)
# ---------------------------------------------------------------------------
JAC_INF = (1, 1, 0)


def jac_is_inf(J):
    return J[2] == 0


def jac_on_curve(J):
    X, Y, Z = J
    if Z == 0:
        return True
    Z2 = (Z * Z) % P
    Z4 = (Z2 * Z2) % P
    Z6 = (Z4 * Z2) % P
    return (Y * Y - (X * X * X + A * X * Z4 + B * Z6)) % P == 0


def jac_from_aff(pt, lam=1):
    if pt is None:
        return JAC_INF
    x, y = pt
    l2 = (lam * lam) % P
    l3 = (l2 * lam) % P
    return ((x * l2) % P, (y * l3) % P, lam % P)


def jac_to_aff(J, fc=None):
    X, Y, Z = J
    if Z == 0:
        return None
    if fc is None:
        zinv = pow(Z, -1, P)
        z2 = (zinv * zinv) % P
        z3 = (z2 * zinv) % P
        return ((X * z2) % P, (Y * z3) % P)
    zinv = fc.inv(Z)
    z2 = fc.sqr(zinv)
    z3 = fc.mul(z2, zinv)
    return (fc.mul(X, z2), fc.mul(Y, z3))


def jac_dbl_neg3(J, fc=None):
    """Exact 3M + 5S Jacobian doubling for a = -3 (EFD dbl-2001-b)."""
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return JAC_INF
    if fc is None:
        delta = (Z * Z) % P
        gamma = (Y * Y) % P
        beta = (X * gamma) % P
        alpha = (3 * (X - delta) * (X + delta)) % P
        X3 = (alpha * alpha - 8 * beta) % P
        Z3 = ((Y + Z) * (Y + Z) - gamma - delta) % P
        Y3 = (alpha * (4 * beta - X3) - 8 * gamma * gamma) % P
        return (X3, Y3, Z3)
    delta = fc.sqr(Z)                               # S1
    gamma = fc.sqr(Y)                               # S2
    beta = fc.mul(X, gamma)                         # M1
    alpha = (3 * fc.mul((X - delta) % P, (X + delta) % P)) % P  # M2
    X3 = (fc.sqr(alpha) - 8 * beta) % P             # S3
    Z3 = (fc.sqr((Y + Z) % P) - gamma - delta) % P  # S4
    Y3 = (fc.mul(alpha, (4 * beta - X3) % P) - 8 * fc.sqr(gamma)) % P  # M3, S5
    return (X3, Y3, Z3)


def jac_add(J1, J2, fc=None):
    """Exact 12M + 4S general Jacobian addition (EFD add-1998-cmo-2)."""
    X1, Y1, Z1 = J1
    X2, Y2, Z2 = J2
    if Z1 == 0:
        return J2
    if Z2 == 0:
        return J1
    if fc is None:
        Z1Z1 = (Z1 * Z1) % P
        Z2Z2 = (Z2 * Z2) % P
        U1 = (X1 * Z2Z2) % P
        U2 = (X2 * Z1Z1) % P
        S1 = (Y1 * Z2 * Z2Z2) % P
        S2 = (Y2 * Z1 * Z1Z1) % P
        H = (U2 - U1) % P
        r = (S2 - S1) % P
        if H == 0:
            return jac_dbl_neg3(J1) if r == 0 else JAC_INF
        HH = (H * H) % P
        HHH = (H * HH) % P
        V = (U1 * HH) % P
        X3 = (r * r - HHH - 2 * V) % P
        Y3 = (r * (V - X3) - S1 * HHH) % P
        Z3 = (Z1 * Z2 * H) % P
        return (X3, Y3, Z3)
    Z1Z1 = fc.sqr(Z1)                    # S1
    Z2Z2 = fc.sqr(Z2)                    # S2
    U1 = fc.mul(X1, Z2Z2)                # M1
    U2 = fc.mul(X2, Z1Z1)                # M2
    S1 = fc.mul(fc.mul(Y1, Z2), Z2Z2)    # M3, M4
    S2 = fc.mul(fc.mul(Y2, Z1), Z1Z1)    # M5, M6
    H = (U2 - U1) % P
    r = (S2 - S1) % P
    if H == 0:
        return jac_dbl_neg3(J1, fc) if r == 0 else JAC_INF
    HH = fc.sqr(H)                       # S3
    HHH = fc.mul(H, HH)                  # M7
    V = fc.mul(U1, HH)                   # M8
    X3 = (fc.sqr(r) - HHH - 2 * V) % P   # S4
    Y3 = (fc.mul(r, (V - X3) % P) - fc.mul(S1, HHH)) % P  # M9, M10
    Z3 = fc.mul(fc.mul(Z1, Z2), H)       # M11, M12
    return (X3, Y3, Z3)


def jac_madd(J1, pt2, fc=None):
    """Exact 8M + 3S mixed Jacobian-affine addition (Z2 = 1, EFD madd-2004-hmv)."""
    if pt2 is None:
        return J1
    X1, Y1, Z1 = J1
    x2, y2 = pt2
    if Z1 == 0:
        return (x2, y2, 1)
    if fc is None:
        Z1Z1 = (Z1 * Z1) % P
        U2 = (x2 * Z1Z1) % P
        S2 = (y2 * Z1 * Z1Z1) % P
        H = (U2 - X1) % P
        r = (S2 - Y1) % P
        if H == 0:
            return jac_dbl_neg3(J1) if r == 0 else JAC_INF
        HH = (H * H) % P
        HHH = (H * HH) % P
        V = (X1 * HH) % P
        X3 = (r * r - HHH - 2 * V) % P
        Y3 = (r * (V - X3) - Y1 * HHH) % P
        Z3 = (Z1 * H) % P
        return (X3, Y3, Z3)
    Z1Z1 = fc.sqr(Z1)                    # S1
    U2 = fc.mul(x2, Z1Z1)                # M1
    S2 = fc.mul(fc.mul(y2, Z1), Z1Z1)    # M2, M3
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        return jac_dbl_neg3(J1, fc) if r == 0 else JAC_INF
    HH = fc.sqr(H)                       # S2
    HHH = fc.mul(H, HH)                  # M4
    V = fc.mul(X1, HH)                   # M5
    X3 = (fc.sqr(r) - HHH - 2 * V) % P   # S3
    Y3 = (fc.mul(r, (V - X3) % P) - fc.mul(Y1, HHH)) % P  # M6, M7
    Z3 = fc.mul(Z1, H)                   # M8
    return (X3, Y3, Z3)


def jac_mul_mixed(k, pt, fc=None):
    """Left-to-right binary scalar multiplication using 3M+5S dbl + 8M+3S mixed add."""
    if k == 0 or pt is None:
        return None
    acc = JAC_INF
    for bit in bin(k)[2:]:
        if acc[2] != 0:
            acc = jac_dbl_neg3(acc, fc)
        if bit == "1":
            acc = jac_madd(acc, pt, fc)
    return jac_to_aff(acc, fc)


def jac_mul_general(k, pt, fc=None):
    """Left-to-right binary scalar multiplication using 3M+5S dbl + 12M+4S general add."""
    if k == 0 or pt is None:
        return None
    pt_j = (pt[0], pt[1], 1)
    acc = JAC_INF
    for bit in bin(k)[2:]:
        if acc[2] != 0:
            acc = jac_dbl_neg3(acc, fc)
        if bit == "1":
            acc = jac_add(acc, pt_j, fc)
    return jac_to_aff(acc, fc)


def det_int(label, mod):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (mod - 2)) + 1


def main():
    violations = 0

    # 0. Sanity-check NIST P-256 curve equation and prime order r
    assert aff_on_curve(G)
    rG_jac = jac_mul_mixed(R, G)
    rm1G_jac = jac_mul_mixed(R - 1, G)
    order_r_ok = (rG_jac is None) and (rm1G_jac == aff_neg(G))
    if not order_r_ok:
        violations += 1

    # Edge cases: P + O, O + P, P + (-P) = O, P + P = 2P in both general and mixed
    P_edge = jac_from_aff(G, det_int("T-7956:edge:lam", P))
    G2_aff = aff_dbl(G)
    edge_ok = (
        jac_to_aff(jac_add(P_edge, JAC_INF)) == G
        and jac_to_aff(jac_add(JAC_INF, P_edge)) == G
        and jac_to_aff(jac_madd(JAC_INF, G)) == G
        and jac_to_aff(jac_madd(P_edge, None)) == G
        and jac_is_inf(jac_add(P_edge, jac_from_aff(aff_neg(G), 7)))
        and jac_is_inf(jac_madd(P_edge, aff_neg(G)))
        and jac_to_aff(jac_add(P_edge, jac_from_aff(G, 13))) == G2_aff
        and jac_to_aff(jac_madd(P_edge, G)) == G2_aff
    )
    if not edge_ok:
        violations += 1

    # Verify exact single-op field cost formulas: 3M+5S dbl, 12M+4S add, 8M+3S madd
    fc = FieldCounter()
    J_a = jac_from_aff(G, det_int("T-7956:cost:lam1", P))
    J_b = jac_from_aff(G2_aff, det_int("T-7956:cost:lam2", P))

    fc.reset()
    _ = jac_dbl_neg3(J_a, fc)
    dbl_cost_m, dbl_cost_s, dbl_cost_i = fc.muls, fc.sqrs, fc.invs
    if (dbl_cost_m, dbl_cost_s, dbl_cost_i) != (3, 5, 0):
        violations += 1

    fc.reset()
    _ = jac_add(J_a, J_b, fc)
    add_cost_m, add_cost_s, add_cost_i = fc.muls, fc.sqrs, fc.invs
    if (add_cost_m, add_cost_s, add_cost_i) != (12, 4, 0):
        violations += 1

    fc.reset()
    _ = jac_madd(J_a, G2_aff, fc)
    madd_cost_m, madd_cost_s, madd_cost_i = fc.muls, fc.sqrs, fc.invs
    if (madd_cost_m, madd_cost_s, madd_cost_i) != (8, 3, 0):
        violations += 1

    # Generate 500 deterministic non-trivial curve points by stepping from G
    # Use a fast deterministic chain P_i = [i+1]G with randomized projective Z coordinates
    pts_aff = []
    cur = G
    for _ in range(502):
        pts_aff.append(cur)
        cur = aff_add(cur, G)

    # 1. Verify 500 doublings (3M+5S Jacobian vs affine)
    dbl_checks = 0
    for i in range(500):
        lam = det_int(f"T-7956:dbl:lam:{i}", P)
        J = jac_from_aff(pts_aff[i], lam)
        J_out = jac_dbl_neg3(J)
        aff_out = aff_dbl(pts_aff[i])
        if jac_on_curve(J_out) and jac_to_aff(J_out) == aff_out:
            dbl_checks += 1
        else:
            violations += 1

    # 2. Verify 500 general additions (12M+4S) and 500 mixed additions (8M+3S)
    gen_add_checks = 0
    mixed_add_checks = 0
    for i in range(500):
        P1 = pts_aff[i]
        P2 = pts_aff[(i * 7 + 13) % 500]
        lam1 = det_int(f"T-7956:add:lam1:{i}", P)
        lam2 = det_int(f"T-7956:add:lam2:{i}", P)
        J1 = jac_from_aff(P1, lam1)
        J2 = jac_from_aff(P2, lam2)
        expected_aff = aff_add(P1, P2)

        J_gen = jac_add(J1, J2)
        if jac_on_curve(J_gen) and jac_to_aff(J_gen) == expected_aff:
            gen_add_checks += 1
        else:
            violations += 1

        J_mix = jac_madd(J1, P2)
        if jac_on_curve(J_mix) and jac_to_aff(J_mix) == expected_aff:
            mixed_add_checks += 1
        else:
            violations += 1

    # 3. Verify 30 full 256-bit scalar multiplications [k]G & collect exact field op counts
    scalars = []
    for i in range(30):
        # Ensure full 256-bit scalars (top bit set, < R)
        h = int.from_bytes(hashlib.sha256(f"T-7956:scalar:{i}".encode("ascii")).digest(), "big")
        k = (h | (1 << 255)) % R
        if k < (1 << 254):
            k = R - 1 - (h % (1 << 200))
        scalars.append(k)

    scalar_mul_checks = 0
    fc_aff = FieldCounter()
    fc_jac_mix = FieldCounter()
    fc_jac_gen = FieldCounter()

    res_aff_list = []
    res_mix_list = []
    res_gen_list = []

    for k in scalars:
        r_aff = aff_mul(k, G, fc_aff)
        r_mix = jac_mul_mixed(k, G, fc_jac_mix)
        r_gen = jac_mul_general(k, G, fc_jac_gen)
        res_aff_list.append(r_aff)
        res_mix_list.append(r_mix)
        res_gen_list.append(r_gen)
        if r_aff == r_mix == r_gen and aff_on_curve(r_mix):
            scalar_mul_checks += 1
        else:
            violations += 1

    # Uninstrumented wall-clock benchmark (printed to stdout ONLY, excluded from JSON)
    t0 = time.perf_counter()
    for k in scalars:
        _ = aff_mul(k, G)
    t_aff = time.perf_counter() - t0

    t0 = time.perf_counter()
    for k in scalars:
        _ = jac_mul_mixed(k, G)
    t_mix = time.perf_counter() - t0

    speedup_wall = t_aff / t_mix if t_mix > 0 else 0.0

    # Exact deterministic cost-model comparison (standard P-256 cost ratio S = 0.8M, I = 80M)
    # Also report exact integer counts (muls, sqrs, invs) per 30 scalar multiplications.
    aff_equiv_m_x10 = fc_aff.muls * 10 + fc_aff.sqrs * 8 + fc_aff.invs * 800
    mix_equiv_m_x10 = fc_jac_mix.muls * 10 + fc_jac_mix.sqrs * 8 + fc_jac_mix.invs * 800
    gen_equiv_m_x10 = fc_jac_gen.muls * 10 + fc_jac_gen.sqrs * 8 + fc_jac_gen.invs * 800

    out = {
        "task": "T-7956",
        "ok": violations == 0,
        "violations": violations,
        "curve": "NIST-P256",
        "order_r_ok": order_r_ok,
        "edge_cases_ok": edge_ok,
        "dbl_neg3_muls": dbl_cost_m,
        "dbl_neg3_sqrs": dbl_cost_s,
        "dbl_neg3_invs": dbl_cost_i,
        "gen_add_muls": add_cost_m,
        "gen_add_sqrs": add_cost_s,
        "gen_add_invs": add_cost_i,
        "mixed_add_muls": madd_cost_m,
        "mixed_add_sqrs": madd_cost_s,
        "mixed_add_invs": madd_cost_i,
        "doubling_checks": dbl_checks,
        "general_add_checks": gen_add_checks,
        "mixed_add_checks": mixed_add_checks,
        "scalar_mul_checks": scalar_mul_checks,
        "aff_30_muls": fc_aff.muls,
        "aff_30_sqrs": fc_aff.sqrs,
        "aff_30_invs": fc_aff.invs,
        "jac_mix_30_muls": fc_jac_mix.muls,
        "jac_mix_30_sqrs": fc_jac_mix.sqrs,
        "jac_mix_30_invs": fc_jac_mix.invs,
        "jac_gen_30_muls": fc_jac_gen.muls,
        "jac_gen_30_sqrs": fc_jac_gen.sqrs,
        "jac_gen_30_invs": fc_jac_gen.invs,
        "inv_reduction_ratio_x100": round(fc_aff.invs * 100 / fc_jac_mix.invs),
        "model_speedup_aff_vs_mix_x100": round(aff_equiv_m_x10 * 100 / mix_equiv_m_x10),
        "k0_x_prefix_hex": hex(res_mix_list[0][0])[:18],
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7956 NIST P-256 Jacobian verifier: 30x256-bit [k]G wall-clock "
        f"affine={t_aff:.4f}s vs jac_mixed={t_mix:.4f}s (speedup={speedup_wall:.2f}x)."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
