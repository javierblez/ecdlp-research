#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8274 (ECDLP.R362.H3):
Hisil-Wong-Carter-Dawson (ASIACRYPT 2008) 8M unified addition (add-2008-hwcd-3)
on live Ed25519 (-x^2 + y^2 = 1 + d*x^2*y^2 mod 2^255 - 19).

Verifies:
  1. Ed25519 basepoint B on curve with genuinely unreduced [L]B = O and [L-1]B = -B;
  2. across 50 deterministic random extended-coordinate point pairs/triples (P1, P2, P3)
     with nontrivial projective scaling Z_i in F_p^*:
     - exact T-invariant X3*Y3 == T3*Z3 and curve equation Y3^2 - X3^2 == Z3^2 + d*T3^2 (50/50);
     - exact agreement with affine twisted Edwards addition (50/50);
     - exact identity scaling P1 + (0:1:1:0) == 4*Z1*P1 and (0:1:1:0) + P1 == 4*Z1*P1 (50/50);
     - exact negation cancellation P1 + (-P1) == (0, Z3, Z3, 0) ~ (0:1:1:0) with Z3 != 0 (50/50);
     - exact coordinatewise commutativity P1 + P2 == P2 + P1 (50/50);
     - projective associativity (P1 + P2) + P3 ~ P1 + (P2 + P3) (50/50);
     - unified doubling P1 + P1 ~ [2]P1 via the same addition formula (50/50).

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import hashlib
import json

# RFC 8032 Ed25519 parameters
P = (1 << 255) - 19
D = (-121665 * pow(121666, -1, P)) % P
K2D = (2 * D) % P
L = (1 << 252) + 27742317777372353535851937790883648493

# Standard Ed25519 basepoint B (y = 4/5 mod p, even positive x)
BY = (4 * pow(5, -1, P)) % P


def sqrt_mod_p_ed25519(u: int) -> int:
    """Exact square root mod p = 2^255 - 19 (p = 5 mod 8)."""
    u %= P
    r = pow(u, (P + 3) // 8, P)
    if (r * r) % P != u:
        sqrt_m1 = pow(2, (P - 1) // 4, P)
        r = (r * sqrt_m1) % P
    assert (r * r) % P == u
    return r


BX = sqrt_mod_p_ed25519(((BY * BY - 1) * pow((D * BY * BY + 1) % P, -1, P)) % P)
if BX & 1:
    BX = P - BX
B_PT = (BX, BY)
NUM_TRIALS = 50


def on_curve_affine(pt) -> bool:
    x, y = pt
    return ((-x * x + y * y) - (1 + D * x * x * y * y)) % P == 0


def on_curve_ext(pt) -> bool:
    X, Y, Z, T = pt
    if Z == 0:
        return False
    t_ok = (X * Y - T * Z) % P == 0
    c_ok = ((Y * Y - X * X) - (Z * Z + D * T * T)) % P == 0
    return t_ok and c_ok


def affine_to_ext(pt, z: int = 1):
    x, y = pt
    z %= P
    assert z != 0
    X = (x * z) % P
    Y = (y * z) % P
    T = (x * y % P * z) % P
    return (X, Y, z, T)


def ext_to_affine(pt):
    X, Y, Z, T = pt
    assert Z != 0 and (X * Y - T * Z) % P == 0
    invZ = pow(Z, -1, P)
    return ((X * invZ) % P, (Y * invZ) % P)


def ed_add_affine(P1, P2):
    x1, y1 = P1
    x2, y2 = P2
    x1x2 = (x1 * x2) % P
    y1y2 = (y1 * y2) % P
    dxxyy = (D * x1x2 % P * y1y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + dxxyy) % P, -1, P)) % P
    y3 = ((y1y2 + x1x2) * pow((1 - dxxyy) % P, -1, P)) % P
    return (x3, y3)


def ed_mul_unreduced(k: int, pt):
    """Genuinely unreduced binary double-and-add (never reduces k mod L)."""
    assert k >= 0
    acc = (0, 1)
    cur = pt
    while k > 0:
        if k & 1:
            acc = ed_add_affine(acc, cur)
        cur = ed_add_affine(cur, cur)
        k >>= 1
    return acc


def hwcd_add3(P1, P2):
    """Exact Hisil-Wong-Carter-Dawson 8M unified addition (add-2008-hwcd-3)."""
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 - X2)) % P
    B = ((Y1 + X1) * (Y2 + X2)) % P
    C = (K2D * T1 % P * T2) % P
    D_ = (2 * Z1 * Z2) % P
    E = (B - A) % P
    F = (D_ - C) % P
    G = (D_ + C) % P
    H = (B + A) % P
    X3 = (E * F) % P
    Y3 = (G * H) % P
    Z3 = (F * G) % P
    T3 = (E * H) % P
    return (X3, Y3, Z3, T3)


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (L - 3))


def det_z(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (P - 1))


def main():
    violations = 0

    b_on = on_curve_affine(B_PT)
    negB = ((-B_PT[0]) % P, B_PT[1])
    lB_O = ed_mul_unreduced(L, B_PT) == (0, 1)
    lm1B_negB = ed_mul_unreduced(L - 1, B_PT) == negB
    if not (b_on and lB_O and lm1B_negB):
        violations += 1

    O_ext = (0, 1, 1, 0)
    oo_ok = hwcd_add3(O_ext, O_ext) == (0, 4, 4, 0) and ext_to_affine(hwcd_add3(O_ext, O_ext)) == (0, 1)
    if not oo_ok:
        violations += 1

    add_match_ok = 0
    t_curve_ok = 0
    id_right_ok = 0
    id_left_ok = 0
    neg_cancel_ok = 0
    comm_exact_ok = 0
    assoc_ok = 0
    dbl_unified_ok = 0

    for idx in range(NUM_TRIALS):
        A1 = ed_mul_unreduced(det_scalar(f"T-8274:k1:{idx}"), B_PT)
        A2 = ed_mul_unreduced(det_scalar(f"T-8274:k2:{idx}"), B_PT)
        A3 = ed_mul_unreduced(det_scalar(f"T-8274:k3:{idx}"), B_PT)
        z1 = det_z(f"T-8274:z1:{idx}")
        z2 = det_z(f"T-8274:z2:{idx}")
        z3 = det_z(f"T-8274:z3:{idx}")

        P1 = affine_to_ext(A1, z1)
        P2 = affine_to_ext(A2, z2)
        P3 = affine_to_ext(A3, z3)
        assert on_curve_ext(P1) and on_curve_ext(P2) and on_curve_ext(P3)

        S12 = hwcd_add3(P1, P2)
        S21 = hwcd_add3(P2, P1)
        if on_curve_ext(S12):
            t_curve_ok += 1
        else:
            violations += 1
        if ext_to_affine(S12) == ed_add_affine(A1, A2):
            add_match_ok += 1
        else:
            violations += 1
        if S12 == S21:
            comm_exact_ok += 1
        else:
            violations += 1

        # Identity scaling P1 + O == 4*Z1*P1 and O + P1 == 4*Z1*P1
        scaled = tuple((4 * z1 * c) % P for c in P1)
        if hwcd_add3(P1, O_ext) == scaled:
            id_right_ok += 1
        else:
            violations += 1
        if hwcd_add3(O_ext, P1) == scaled:
            id_left_ok += 1
        else:
            violations += 1

        # Negation cancellation P1 + (-P1) == (0, Z3, Z3, 0) with Z3 != 0
        negP1 = ((-P1[0]) % P, P1[1], P1[2], (-P1[3]) % P)
        inv_res = hwcd_add3(P1, negP1)
        if inv_res[0] == 0 and inv_res[3] == 0 and inv_res[1] == inv_res[2] and inv_res[2] != 0:
            neg_cancel_ok += 1
        else:
            violations += 1

        # Associativity
        L_ass = hwcd_add3(S12, P3)
        R_ass = hwcd_add3(P1, hwcd_add3(P2, P3))
        if on_curve_ext(L_ass) and on_curve_ext(R_ass) and ext_to_affine(L_ass) == ext_to_affine(R_ass):
            assoc_ok += 1
        else:
            violations += 1

        # Unified doubling P1 + P1 ~ [2]P1
        D1 = hwcd_add3(P1, P1)
        if on_curve_ext(D1) and ext_to_affine(D1) == ed_add_affine(A1, A1):
            dbl_unified_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8274",
        "theorem": "ECDLP.R362.H3",
        "curve": "Ed25519",
        "p_hex": hex(P),
        "trials": NUM_TRIALS,
        "basepoint_on_curve": b_on,
        "unreduced_LB_eq_O": lB_O,
        "unreduced_Lm1B_eq_negB": lm1B_negB,
        "oo_exact_ok": oo_ok,
        "add_match_ok": add_match_ok,
        "t_and_curve_ok": t_curve_ok,
        "id_right_4Z_ok": id_right_ok,
        "id_left_4Z_ok": id_left_ok,
        "neg_cancel_ok": neg_cancel_ok,
        "comm_exact_ok": comm_exact_ok,
        "assoc_ok": assoc_ok,
        "dbl_unified_ok": dbl_unified_ok,
        "violations": violations,
        "ok": (
            violations == 0
            and add_match_ok == NUM_TRIALS
            and t_curve_ok == NUM_TRIALS
            and id_right_ok == NUM_TRIALS
            and id_left_ok == NUM_TRIALS
            and neg_cancel_ok == NUM_TRIALS
            and comm_exact_ok == NUM_TRIALS
            and assoc_ok == NUM_TRIALS
            and dbl_unified_ok == NUM_TRIALS
        ),
    }

    print(
        f"T-8274 HWCD 8M add-2008-hwcd-3 verifier on Ed25519: add={add_match_ok}/{NUM_TRIALS}, "
        f"id={id_right_ok}/{NUM_TRIALS}, neg={neg_cancel_ok}/{NUM_TRIALS}, "
        f"dbl={dbl_unified_ok}/{NUM_TRIALS}, violations={violations}"
    )
    assert out["ok"], "Verification failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
