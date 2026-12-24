#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8158 (ECDLP.R387J0.H3):
3M+4S (and equivalent 2M+5S) a = 0 Jacobian doubling curve preservation on secp256k1.

Verifies:
1. Exact secp256k1 parameters (p = 2^256 - 2^32 - 977, b = 7, prime order r, G, beta).
2. Unreduced binary scalar multiplication [r]G = O and [r - 1]G = -G using the exact
   a = 0 Jacobian doubling formula (no k % r reduction inside scalar multiplication).
3. 50 deterministic random secp256k1 points lifted to random non-trivial Jacobian
   representatives (X1, Y1, Z1) = (x*u^2, y*u^3, u) with Z1 != 1:
   - Exact curve equation preservation Y3^2 = X3^3 + 7 * Z3^6 (mod p) (50/50).
   - Bit-for-bit equivalence between 2M+5S D = 2*((X1+B)^2 - A - C) and 3M+4S D = 4*X1*B (50/50),
     with exact live field operation counts (3M+4S and 2M+5S).
   - Bit-for-bit equality (X3/Z3^2, Y3/Z3^3) == affine_dbl(x, y) (50/50).
   - Projective scaling invariance under random v in F_p^* (50/50).
   - Exact CM phi-equivariance jac_dbl(beta*X1, Y1, Z1) == (beta*X3, Y3, Z3) (50/50).
"""

import hashlib
import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


def on_affine(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def on_jacobian(pt):
    X, Y, Z = pt
    if Z == 0:
        return True
    Z2 = (Z * Z) % P
    Z6 = (Z2 * Z2 % P * Z2) % P
    return (Y * Y - (X * X * X + B * Z6)) % P == 0


def to_affine(pt):
    X, Y, Z = pt
    if Z == 0:
        return None
    invZ = pow(Z, P - 2, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def affine_dbl(pt):
    if pt is None:
        return None
    x, y = pt
    if y == 0:
        return None
    lam = (3 * x * x * pow((2 * y) % P, P - 2, P)) % P
    x3 = (lam * lam - 2 * x) % P
    y3 = (lam * (x - x3) - y) % P
    return (x3, y3)


def jac_dbl_sq_form(pt):
    """Exact prompt formula: D = 2*((X1 + B)^2 - A - C) [2M + 5S]."""
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0), (0, 0)
    muls = 0
    sqs = 0
    A = (X1 * X1) % P; sqs += 1
    B_ = (Y1 * Y1) % P; sqs += 1
    C = (B_ * B_) % P; sqs += 1
    t = (X1 + B_) % P
    D = (2 * ((t * t) % P - A - C)) % P; sqs += 1
    E = (3 * A) % P
    F = (E * E) % P; sqs += 1
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P; muls += 1
    Z3 = (2 * ((Y1 * Z1) % P)) % P; muls += 1
    return (X3, Y3, Z3), (muls, sqs)


def jac_dbl_3m4s(pt):
    """3M + 4S form: D = 4 * X1 * B."""
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0), (0, 0)
    muls = 0
    sqs = 0
    A = (X1 * X1) % P; sqs += 1
    B_ = (Y1 * Y1) % P; sqs += 1
    C = (B_ * B_) % P; sqs += 1
    D = (4 * ((X1 * B_) % P)) % P; muls += 1
    E = (3 * A) % P
    F = (E * E) % P; sqs += 1
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P; muls += 1
    Z3 = (2 * ((Y1 * Z1) % P)) % P; muls += 1
    return (X3, Y3, Z3), (muls, sqs)


def jac_add(p1, p2):
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    if Z1 == 0:
        return p2
    if Z2 == 0:
        return p1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 % P * Z2Z2) % P
    S2 = (Y2 * Z1 % P * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_dbl_3m4s(p1)[0]
        return (1, 1, 0)
    H = (U2 - U1) % P
    I = ((2 * H) * (2 * H)) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def jac_smul_unreduced(k, pt_affine):
    """Unreduced binary Jacobian scalar multiplication (never reduces k mod R)."""
    assert k >= 0
    acc = (1, 1, 0)
    cur = (pt_affine[0], pt_affine[1], 1)
    n = k
    while n > 0:
        if n & 1:
            acc = jac_add(acc, cur)
        cur = jac_dbl_3m4s(cur)[0]
        n >>= 1
    return to_affine(acc)


def main():
    G = (GX, GY)
    assert on_affine(G)
    assert (BETA * BETA + BETA + 1) % P == 0
    assert pow(BETA, 3, P) == 1

    # Unreduced generator order check using our 3M+4S Jacobian doubling
    rG = jac_smul_unreduced(R, G)
    rm1G = jac_smul_unreduced(R - 1, G)
    assert rG is None
    assert rm1G == (GX, (-GY) % P)

    n_tests = 50
    curve_preserved = 0
    affine_matched = 0
    forms_identical = 0
    op_counts_3m4s_ok = 0
    op_counts_2m5s_ok = 0
    scaling_ok = 0
    cm_equiv_ok = 0
    nontrivial_z = 0

    for k in range(n_tests):
        d1 = hashlib.sha256(f"T-8158-scalar-{k}".encode()).digest()
        s = (int.from_bytes(d1, "big") % (R - 1)) + 1
        pt = jac_smul_unreduced(s, G)
        assert pt is not None and on_affine(pt)
        x, y = pt

        # Lift to random non-trivial Jacobian representative (u != 0, 1)
        d2 = hashlib.sha256(f"T-8158-z-{k}".encode()).digest()
        u = (int.from_bytes(d2, "big") % (P - 2)) + 2
        u2 = (u * u) % P
        u3 = (u2 * u) % P
        J = ((x * u2) % P, (y * u3) % P, u)
        assert J[2] != 1
        nontrivial_z += 1
        assert on_jacobian(J)

        J3_sq, ops_sq = jac_dbl_sq_form(J)
        J3_m, ops_m = jac_dbl_3m4s(J)
        assert J3_sq == J3_m
        forms_identical += 1
        assert ops_sq == (2, 5)
        op_counts_2m5s_ok += 1
        assert ops_m == (3, 4)
        op_counts_3m4s_ok += 1

        # H3: Y3^2 = X3^3 + 7 * Z3^6 (mod p)
        assert on_jacobian(J3_sq)
        curve_preserved += 1

        # Exact agreement with affine doubling
        aff_from_jac = to_affine(J3_sq)
        aff_direct = affine_dbl(pt)
        assert aff_from_jac == aff_direct
        affine_matched += 1

        # Projective scaling invariance under random v
        d3 = hashlib.sha256(f"T-8158-scale-{k}".encode()).digest()
        v = (int.from_bytes(d3, "big") % (P - 2)) + 2
        v2 = (v * v) % P
        v3 = (v2 * v) % P
        v4 = (v2 * v2) % P
        v8 = (v4 * v4) % P
        v12 = (v8 * v4) % P
        J_scaled = ((J[0] * v2) % P, (J[1] * v3) % P, (J[2] * v) % P)
        J3_scaled, _ = jac_dbl_sq_form(J_scaled)
        assert J3_scaled == ((J3_sq[0] * v8) % P, (J3_sq[1] * v12) % P, (J3_sq[2] * v4) % P)
        scaling_ok += 1

        # Exact CM phi-equivariance in Jacobian coordinates (same Z3!)
        J_phi = ((BETA * J[0]) % P, J[1], J[2])
        J3_phi, _ = jac_dbl_sq_form(J_phi)
        assert J3_phi == ((BETA * J3_sq[0]) % P, J3_sq[1], J3_sq[2])
        cm_equiv_ok += 1

    result = {
        "task_id": "T-8158",
        "theorem": "ECDLP.R387J0.H3",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "b": B,
        "basepoint_on_curve": on_affine(G),
        "unreduced_rG_eq_O": rG is None,
        "unreduced_rm1G_eq_negG": rm1G == (GX, (-GY) % P),
        "points_tested": n_tests,
        "nontrivial_Z_tested": nontrivial_z,
        "h3_curve_preserved_ok": curve_preserved,
        "affine_doubling_matched_ok": affine_matched,
        "forms_2m5s_3m4s_identical_ok": forms_identical,
        "op_counts_3m4s_exact_ok": op_counts_3m4s_ok,
        "op_counts_2m5s_exact_ok": op_counts_2m5s_ok,
        "projective_scaling_ok": scaling_ok,
        "cm_phi_equivariance_ok": cm_equiv_ok,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
