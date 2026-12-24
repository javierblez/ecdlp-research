#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8252 (ECDLP.R361.H2):
Renes-Costello-Batina (EUROCRYPT 2016, Algorithm 1) complete projective addition
on NIST P-256: point-negation cancellation P + (-P) ~ O, exact coordinatewise
commutativity P1 + P2 = P2 + P1, projective associativity (P1 + P2) + P3 ~ P1 + (P2 + P3),
identity completeness P + O ~ P and O + O = O, doubling consistency P + P ~ [2]P,
and affine-addition equivalence.

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# FIPS 186-4 / SEC 2 NIST P-256 parameters
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
B3 = (3 * B) % P
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
NUM_TRIALS = 50


def on_curve_affine(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def on_curve_proj(pt) -> bool:
    X, Y, Z = pt
    if X == 0 and Y == 0 and Z == 0:
        return False
    return (Y * Y * Z - (X * X * X + A * X * Z * Z + B * Z * Z * Z)) % P == 0


def proj_eq(P1, P2) -> bool:
    """Exact projective equivalence (X1:Y1:Z1) ~ (X2:Y2:Z2) in P^2(F_p)."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    if (X1 == 0 and Y1 == 0 and Z1 == 0) or (X2 == 0 and Y2 == 0 and Z2 == 0):
        return False
    return (
        (X1 * Y2 - Y1 * X2) % P == 0
        and (X1 * Z2 - Z1 * X2) % P == 0
        and (Y1 * Z2 - Z1 * Y2) % P == 0
    )


def proj_to_affine(pt):
    X, Y, Z = pt
    if Z == 0:
        assert X == 0 and Y != 0, "Invalid point at infinity"
        return None
    invZ = pow(Z, -1, P)
    return ((X * invZ) % P, (Y * invZ) % P)


def affine_to_proj(pt, z_scale: int = 1):
    if pt is None:
        return (0, z_scale % P, 0)
    x, y = pt
    z = z_scale % P
    assert z != 0
    return ((x * z) % P, (y * z) % P, z)


def ec_add_affine(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add (never reduces k mod R)."""
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add_affine(acc, cur)
        cur = ec_add_affine(cur, cur)
        k >>= 1
    return acc


def rcb_add_algo1(P1, P2):
    """Exact Renes-Costello-Batina (EUROCRYPT 2016, Algorithm 1) complete addition."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    t0 = (X1 * X2) % P
    t1 = (Y1 * Y2) % P
    t2 = (Z1 * Z2) % P
    t3 = (X1 + Y1) % P
    t4 = (X2 + Y2) % P
    t3 = (t3 * t4) % P
    t4 = (t0 + t1) % P
    t3 = (t3 - t4) % P
    t4 = (X1 + Z1) % P
    t5 = (X2 + Z2) % P
    t4 = (t4 * t5) % P
    t5 = (t0 + t2) % P
    t4 = (t4 - t5) % P
    t5 = (Y1 + Z1) % P
    X3 = (Y2 + Z2) % P
    t5 = (t5 * X3) % P
    X3 = (t1 + t2) % P
    t5 = (t5 - X3) % P
    Z3 = (A * t4) % P
    X3 = (B3 * t2) % P
    Z3 = (X3 + Z3) % P
    X3 = (t1 - Z3) % P
    Z3 = (t1 + Z3) % P
    Y3 = (X3 * Z3) % P
    t1 = (t0 + t0) % P
    t1 = (t1 + t0) % P
    t2 = (A * t2) % P
    t4 = (B3 * t4) % P
    t1 = (t1 + t2) % P
    t2 = (t0 - t2) % P
    t2 = (A * t2) % P
    t4 = (t4 + t2) % P
    t0 = (t1 * t4) % P
    Y3 = (Y3 + t0) % P
    t0 = (t5 * t4) % P
    X3 = (t3 * X3) % P
    X3 = (X3 - t0) % P
    t0 = (t3 * t1) % P
    Z3 = (t5 * Z3) % P
    Z3 = (Z3 + t0) % P
    return (X3, Y3, Z3)


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def det_z(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (P - 1))


def main():
    violations = 0

    # 1. Certify NIST P-256 basepoint with unreduced [R]G = O and [R-1]G = -G
    g_on = on_curve_affine(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    O_proj = (0, 1, 0)
    oo_exact = rcb_add_algo1(O_proj, O_proj) == O_proj
    if not oo_exact:
        violations += 1

    comm_exact_ok = 0
    assoc_proj_ok = 0
    inv_cancel_ok = 0
    inv_y3_nonzero_ok = 0
    affine_match_ok = 0
    doubling_ok = 0
    identity_ok = 0
    neg_hom_ok = 0

    for idx in range(NUM_TRIALS):
        k1 = det_scalar(f"T-8252:k1:{idx}")
        k2 = det_scalar(f"T-8252:k2:{idx}")
        k3 = det_scalar(f"T-8252:k3:{idx}")
        z1 = det_z(f"T-8252:z1:{idx}")
        z2 = det_z(f"T-8252:z2:{idx}")
        z3 = det_z(f"T-8252:z3:{idx}")

        A1 = ec_mul_unreduced(k1, G)
        A2 = ec_mul_unreduced(k2, G)
        A3 = ec_mul_unreduced(k3, G)
        P1 = affine_to_proj(A1, z1)
        P2 = affine_to_proj(A2, z2)
        P3 = affine_to_proj(A3, z3)
        assert on_curve_proj(P1) and on_curve_proj(P2) and on_curve_proj(P3)

        # (a) Exact coordinatewise commutativity: P1 + P2 == P2 + P1
        S12 = rcb_add_algo1(P1, P2)
        S21 = rcb_add_algo1(P2, P1)
        if S12 == S21 and on_curve_proj(S12):
            comm_exact_ok += 1
        else:
            violations += 1

        # (b) Exact agreement with affine Weierstrass addition
        if proj_to_affine(S12) == ec_add_affine(A1, A2):
            affine_match_ok += 1
        else:
            violations += 1

        # (c) Projective associativity: (P1 + P2) + P3 ~ P1 + (P2 + P3)
        lhs = rcb_add_algo1(S12, P3)
        rhs = rcb_add_algo1(P1, rcb_add_algo1(P2, P3))
        if proj_eq(lhs, rhs) and on_curve_proj(lhs) and on_curve_proj(rhs):
            assoc_proj_ok += 1
        else:
            violations += 1

        # (d) Point-negation cancellation: P1 + (-P1) = (0, Y3, 0) ~ (0:1:0) with Y3 != 0
        negP1 = (P1[0], (-P1[1]) % P, P1[2])
        inv_res = rcb_add_algo1(P1, negP1)
        if inv_res[0] == 0 and inv_res[2] == 0 and proj_eq(inv_res, O_proj):
            inv_cancel_ok += 1
        else:
            violations += 1
        if inv_res[1] != 0:
            inv_y3_nonzero_ok += 1
        else:
            violations += 1

        # (e) Exception-free doubling via the SAME addition formula: P1 + P1 ~ [2]P1
        dbl_res = rcb_add_algo1(P1, P1)
        if on_curve_proj(dbl_res) and proj_to_affine(dbl_res) == ec_add_affine(A1, A1):
            doubling_ok += 1
        else:
            violations += 1

        # (f) Identity completeness: P1 + O ~ P1 and O + P1 ~ P1
        id_r = rcb_add_algo1(P1, O_proj)
        id_l = rcb_add_algo1(O_proj, P1)
        if id_r == id_l and proj_eq(id_r, P1):
            identity_ok += 1
        else:
            violations += 1

        # (g) Negation homomorphism: (-P1) + (-P2) == (-X3, Y3, -Z3) mod P
        negP2 = (P2[0], (-P2[1]) % P, P2[2])
        neg_sum = rcb_add_algo1(negP1, negP2)
        if neg_sum == ((-S12[0]) % P, S12[1], (-S12[2]) % P):
            neg_hom_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8252",
        "theorem": "ECDLP.R361.H2",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "trials": NUM_TRIALS,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "oo_exact": oo_exact,
        "commutativity_exact_ok": comm_exact_ok,
        "associativity_proj_ok": assoc_proj_ok,
        "inverse_cancel_ok": inv_cancel_ok,
        "inverse_y3_nonzero_ok": inv_y3_nonzero_ok,
        "affine_match_ok": affine_match_ok,
        "doubling_ok": doubling_ok,
        "identity_ok": identity_ok,
        "negation_hom_ok": neg_hom_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and comm_exact_ok == NUM_TRIALS
            and assoc_proj_ok == NUM_TRIALS
            and inv_cancel_ok == NUM_TRIALS
            and inv_y3_nonzero_ok == NUM_TRIALS
            and affine_match_ok == NUM_TRIALS
            and doubling_ok == NUM_TRIALS
            and identity_ok == NUM_TRIALS
            and neg_hom_ok == NUM_TRIALS
        ),
    }

    print(
        f"T-8252 RCB Algorithm 1 verifier on NIST P-256: "
        f"comm={comm_exact_ok}/{NUM_TRIALS}, assoc={assoc_proj_ok}/{NUM_TRIALS}, "
        f"inv={inv_cancel_ok}/{NUM_TRIALS}, dbl={doubling_ok}/{NUM_TRIALS}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
