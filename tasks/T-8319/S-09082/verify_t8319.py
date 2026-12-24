#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8319 (ECDLP.R365.H2):
Okamoto special-soundness rewinding extraction of representation (x1*, x2*).

Over NIST P-256 (named curve required by the task):
  1. certifies basepoint G on curve, unreduced [r]G = O and [r-1]G = -G;
  2. across 30 deterministic runs fixes H = [alpha]G and witness (x1,x2)
     with Y = [x1]G + [x2]H = [y]G; forms nonce commitment T = [r1]G + [r2]H
     and two accepting transcripts with distinct challenges c, c':
       s_i = r_i + c*x_i mod r, s_i' = r_i + c'*x_i mod r;
     verifies both transcripts satisfy [s1]G+[s2]H = T+[c]Y;
  3. sets inv = (c - c')^(-1) mod r, x1* = (s1-s1')*inv mod r,
     x2* = (s2-s2')*inv mod r, verifies the H2 scalar congruence
     (x1* + alpha*x2* - y) mod r == 0 and exact curve equality
     [x1*]G + [x2*]H = Y on 30/30 runs.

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
NUM_RUNS = 30


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add_aff(P1, P2):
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


def jac_dbl(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Y == 0 or Z == 0:
        return None
    XX = (X * X) % P
    YY = (Y * Y) % P
    YYYY = (YY * YY) % P
    S = (4 * X * YY) % P
    ZZ = (Z * Z) % P
    M = (3 * (X - ZZ) * (X + ZZ)) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * YYYY) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add_aff(Pt, Qaff):
    if Pt is None:
        return (Qaff[0], Qaff[1], 1)
    if Qaff is None:
        return Pt
    X1, Y1, Z1 = Pt
    x2, y2 = Qaff
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Pt)
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Z == 0:
        return None
    Zi = pow(Z, -1, P)
    Zi2 = (Zi * Zi) % P
    Zi3 = (Zi2 * Zi) % P
    return ((X * Zi2) % P, (Y * Zi3) % P)


def ec_mul(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = jac_add_aff(acc, cur)
        cur_j = jac_dbl((cur[0], cur[1], 1))
        cur = jac_to_aff(cur_j) if cur_j is not None else pt
        k >>= 1
    return jac_to_aff(acc)


def ec_mul_unreduced(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = jac_add_aff(acc, cur)
        cur_j = jac_dbl((cur[0], cur[1], 1))
        cur = jac_to_aff(cur_j) if cur_j is not None else None
        if cur is None:
            cur = pt
        k >>= 1
    return jac_to_aff(acc)


def det_scalar(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (mod_val - 1))


def main():
    violations = 0
    g_on = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    transcript_ok = 0
    scalar_congruence_ok = 0
    extraction_ok = 0
    challenge_distinct_ok = 0

    for trial in range(NUM_RUNS):
        alpha = det_scalar(f"T-8319:alpha:{trial}", R)
        x1 = det_scalar(f"T-8319:x1:{trial}", R)
        x2 = det_scalar(f"T-8319:x2:{trial}", R)
        H = ec_mul(alpha, G)
        Y = ec_add_aff(ec_mul(x1, G), ec_mul(x2, H))
        y_scalar = (x1 + alpha * x2) % R
        if Y != ec_mul(y_scalar, G):  # internal consistency of witness
            violations += 1
        r1 = det_scalar(f"T-8319:r1:{trial}", R)
        r2 = det_scalar(f"T-8319:r2:{trial}", R)
        t_scalar = (r1 + alpha * r2) % R
        T = ec_add_aff(ec_mul(r1, G), ec_mul(r2, H))
        if T != ec_mul(t_scalar, G):  # same commitment T = [t]G
            violations += 1
        c = det_scalar(f"T-8319:c:{trial}", R)
        cprime = (c + det_scalar(f"T-8319:dc:{trial}", R)) % R
        if cprime != c:
            challenge_distinct_ok += 1
        else:
            violations += 1
        s1 = (r1 + c * x1) % R
        s2 = (r2 + c * x2) % R
        s1p = (r1 + cprime * x1) % R
        s2p = (r2 + cprime * x2) % R
        lhs1 = ec_add_aff(ec_mul(s1, G), ec_mul(s2, H))
        rhs1 = ec_add_aff(T, ec_mul(c, Y))
        lhs2 = ec_add_aff(ec_mul(s1p, G), ec_mul(s2p, H))
        rhs2 = ec_add_aff(T, ec_mul(cprime, Y))
        if lhs1 == rhs1 and lhs2 == rhs2:
            transcript_ok += 1
        else:
            violations += 1

        inv = pow((c - cprime) % R, -1, R)
        x1star = ((s1 - s1p) % R * inv) % R
        x2star = ((s2 - s2p) % R * inv) % R
        if (
            ((x1star + alpha * x2star - y_scalar) % R) == 0
            and ((c - cprime) * inv) % R == 1
        ):
            scalar_congruence_ok += 1
        else:
            violations += 1
        Yrec = ec_add_aff(ec_mul(x1star, G), ec_mul(x2star, H))
        if Yrec == Y and on_curve(Yrec):
            extraction_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8319",
        "theorem": "ECDLP.R365.H2",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "runs": NUM_RUNS,
        "distinct_challenge_pairs_ok": challenge_distinct_ok,
        "accepting_transcript_pairs_ok": transcript_ok,
        "h2_scalar_congruence_ok": scalar_congruence_ok,
        "rewound_representation_curve_ok": extraction_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and challenge_distinct_ok == NUM_RUNS
            and transcript_ok == NUM_RUNS
            and scalar_congruence_ok == NUM_RUNS
            and extraction_ok == NUM_RUNS
        ),
    }
    print("T-8319 Okamoto rewinding extraction verifier on NIST P-256: 30 runs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
