#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8251 (ECDLP.R361.H1):
Renes-Costello-Batina Algorithm 1 complete projective addition identity-element exactness.

Implements RCB Algorithm 1 straight-line 40-step formulas over F_p on
E: Y^2*Z = X^3 + a*X*Z^2 + b*Z^3, and on NIST P-256 (a = -3) verifies:
  1. basepoint on curve with unreduced [r]G = O and [r-1]G = -G;
  2. across 50 deterministic points P (including non-trivial projective
     rescalings lambda*P): P + O = (Y*X, Y^2, Y*Z) exact and projectively P,
     O + P = (Y*X, Y^2, Y*Z) exact and projectively P;
  3. O + O = (0, 1, 0) exact;
  4. edge checks: 20/20 P + (-P) projectively O = (0:1:0), and 20/20
     P + P matches affine doubling.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
NUM_POINTS = 50
NUM_EDGE = 20


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def rcb_alg1(Pt, Qt, a, b, p):
    X1, Y1, Z1 = Pt
    X2, Y2, Z2 = Qt
    b3 = (3 * b) % p
    t0 = (X1 * X2) % p
    t1 = (Y1 * Y2) % p
    t2 = (Z1 * Z2) % p
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % p
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % p
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % p
    Z3 = (a * t4 + b3 * t2) % p
    X3 = (t1 - Z3) % p
    Z3 = (t1 + Z3) % p
    Y3 = (X3 * Z3) % p
    t1 = (t0 + t0 + t0 + a * t2) % p
    t2 = (a * (t0 - a * t2)) % p
    t4 = (b3 * t4 + t2) % p
    t0 = (t1 * t4) % p
    Y3 = (Y3 + t0) % p
    t0 = (t5 * t4) % p
    X3 = (t3 * X3 - t0) % p
    t0 = (t3 * t1) % p
    Z3 = (t5 * Z3 + t0) % p
    return (X3, Y3, Z3)


def proj_eq(P1, P2, p):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    return (
        (X1 * Z2 - X2 * Z1) % p == 0
        and (Y1 * Z2 - Y2 * Z1) % p == 0
    )


def det_scalar(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (mod_val - 3))


def main():
    violations = 0
    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    O = (0, 1, 0)
    p_o_exact = 0
    o_p_exact = 0
    p_o_projective = 0
    o_p_projective = 0

    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8251:pt:{idx}", R)
        aff = ec_mul_unreduced(k, G)
        assert aff is not None and on_curve(aff)
        lam = det_scalar(f"T-8251:lam:{idx}", P)
        Pt = ((aff[0] * lam) % P, (aff[1] * lam) % P, lam % P)
        X, Y, Z = Pt
        expected = ((Y * X) % P, (Y * Y) % P, (Y * Z) % P)
        out_po = rcb_alg1(Pt, O, A, B, P)
        out_op = rcb_alg1(O, Pt, A, B, P)
        if out_po == expected:
            p_o_exact += 1
        else:
            violations += 1
        if out_op == expected:
            o_p_exact += 1
        else:
            violations += 1
        if proj_eq(out_po, Pt, P):
            p_o_projective += 1
        else:
            violations += 1
        if proj_eq(out_op, Pt, P):
            o_p_projective += 1
        else:
            violations += 1

    o_plus_o = rcb_alg1(O, O, A, B, P)
    o_plus_o_ok = (o_plus_o == (0, 1, 0))
    if not o_plus_o_ok:
        violations += 1

    p_plus_negp_ok = 0
    p_plus_p_ok = 0
    for idx in range(NUM_EDGE):
        k = det_scalar(f"T-8251:edge:{idx}", R)
        aff = ec_mul_unreduced(k, G)
        assert aff is not None and on_curve(aff)
        x, y = aff
        Pt = (x, y, 1)
        Npt = (x, (-y) % P, 1)
        out_neg = rcb_alg1(Pt, Npt, A, B, P)
        if out_neg[0] == 0 and out_neg[2] == 0 and out_neg[1] != 0:
            p_plus_negp_ok += 1
        else:
            violations += 1
        out_dbl = rcb_alg1(Pt, Pt, A, B, P)
        dbl = ec_add(aff, aff)
        if dbl is not None and proj_eq(out_dbl, (dbl[0], dbl[1], 1), P):
            p_plus_p_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8251",
        "theorem": "ECDLP.R361.H1",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "a_hex": hex(A),
        "b_hex": hex(B),
        "points_tested": NUM_POINTS,
        "p_plus_o_exact_ok": p_o_exact,
        "o_plus_p_exact_ok": o_p_exact,
        "p_plus_o_projective_ok": p_o_projective,
        "o_plus_p_projective_ok": o_p_projective,
        "o_plus_o_exact_ok": o_plus_o_ok,
        "edge_points_tested": NUM_EDGE,
        "p_plus_negp_infty_ok": p_plus_negp_ok,
        "p_plus_p_doubling_ok": p_plus_p_ok,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and p_o_exact == NUM_POINTS
            and o_p_exact == NUM_POINTS
            and p_o_projective == NUM_POINTS
            and o_p_projective == NUM_POINTS
            and o_plus_o_ok
            and p_plus_negp_ok == NUM_EDGE
            and p_plus_p_ok == NUM_EDGE
        ),
    }
    print("T-8251 RCB Algorithm 1 identity-edge verifier on NIST P-256: 50 points + 20 edges.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
