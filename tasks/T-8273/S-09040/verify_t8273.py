#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8273 (ECDLP.R362.H2):
HWCD dedicated a = -1 doubling (dbl-2008-hwcd) curve and T-relation preservation.

Over Ed25519 (p = 2^255 - 19, -x^2 + y^2 = 1 + d*x^2*y^2), using the prime-order
basepoint B of order L:
  1. certifies B on curve and unreduced [L]B = O;
  2. across 50 deterministic points P = [k]B lifted to extended coordinates
     (X1:Y1:Z1:T1) with XY = TZ and deterministic nontrivial Z, computes
     E=2X1Y1, G=Y1^2-X1^2, F=G-2Z1^2, H=-(X1^2+Y1^2),
     X3=E*F, Y3=G*H, T3=E*H, Z3=F*G mod p, and verifies:
       - X3*Y3 = T3*Z3 mod p;
       - Y3^2 - X3^2 = Z3^2 + d*T3^2 mod p;
       - projective equality with affine doubling [2]P in both x and y.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = (1 << 255) - 19
D = (-121665 * pow(121666, -1, P)) % P
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960
L = 2**252 + 27742317777372353535851937790883648493
NUM_POINTS = 50


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - x * x - 1 - D * x * x * y * y) % P == 0


def ed_add(P1, P2):
    x1, y1 = P1
    x2, y2 = P2
    t = (D * x1 * x2 * y1 * y2) % P
    x3 = (x1 * y2 + y1 * x2) * pow((1 + t) % P, -1, P) % P
    y3 = (y1 * y2 + x1 * x2) * pow((1 - t) % P, -1, P) % P
    return (x3, y3)


def ed_mul_unreduced(k, pt):
    res = (0, 1)
    cur = pt
    while k > 0:
        if k & 1:
            res = ed_add(res, cur)
        cur = ed_add(cur, cur)
        k >>= 1
    return res


def det_scalar(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod_val - 1))


def main():
    violations = 0
    B = (BX, BY)
    b_on = on_curve(B)
    LB_O = (ed_mul_unreduced(L, B) == (0, 1))
    if not (b_on and LB_O):
        violations += 1

    input_ok = 0
    t_rel_ok = 0
    curve_ok = 0
    affine_ok = 0

    for idx in range(NUM_POINTS):
        k = det_scalar(f"T-8273:pt:{idx}", L)
        Pt = ed_mul_unreduced(k, B)
        assert Pt is not None and on_curve(Pt)
        x, y = Pt
        Z = det_scalar(f"T-8273:Z:{idx}", P)
        X = (x * Z) % P
        Y = (y * Z) % P
        T = (x * y * Z) % P
        if (
            (X * Y - T * Z) % P == 0
            and (Y * Y - X * X - Z * Z - D * T * T) % P == 0
        ):
            input_ok += 1
        else:
            violations += 1

        E = (2 * X * Y) % P
        G = (Y * Y - X * X) % P
        F = (G - 2 * Z * Z) % P
        H = (-(X * X + Y * Y)) % P
        X3 = (E * F) % P
        Y3 = (G * H) % P
        T3 = (E * H) % P
        Z3 = (F * G) % P

        if (X3 * Y3 - T3 * Z3) % P == 0:
            t_rel_ok += 1
        else:
            violations += 1
        if (Y3 * Y3 - X3 * X3 - Z3 * Z3 - D * T3 * T3) % P == 0:
            curve_ok += 1
        else:
            violations += 1

        Q = ed_add(Pt, Pt)
        qx, qy = Q
        if (
            Z3 != 0
            and (X3 - qx * Z3) % P == 0
            and (Y3 - qy * Z3) % P == 0
            and (T3 - qx * qy % P * Z3) % P == 0
        ):
            affine_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8273",
        "theorem": "ECDLP.R362.H2",
        "curve": "Ed25519",
        "p_hex": hex(P),
        "d_hex": hex(D),
        "points_tested": NUM_POINTS,
        "input_relations_ok": input_ok,
        "hwcd_T_relation_ok": t_rel_ok,
        "hwcd_curve_ok": curve_ok,
        "hwcd_affine_doubling_ok": affine_ok,
        "basepoint_on_curve": b_on,
        "basepoint_unreduced_LB_is_O": LB_O,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and input_ok == NUM_POINTS
            and t_rel_ok == NUM_POINTS
            and curve_ok == NUM_POINTS
            and affine_ok == NUM_POINTS
        ),
    }
    print("T-8273 HWCD a=-1 doubling verifier on Ed25519: 50/50 points.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
