#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8233 (ECDLP.R360.H2):
Vanishing of Semaev f_3 on elliptic-curve group-law triples P1 + P2 + P3 = O.

Over NIST P-256 (named curve explicitly requested by the task), across 50
deterministic point pairs (P1, P2) with distinct x-coordinates, computes
P+ = P1 + P2 and P- = P1 - P2 and verifies:
  1. f_3(x(P1), x(P2), x(P+)) = 0 and f_3(x(P1), x(P2), x(P-)) = 0 mod p;
  2. the 2-to-1 root pair: x(P+) and x(P-) are distinct roots of the quadratic
     (x1-x2)^2 z^2 - 2((x1+x2)(x1*x2+a)+2b) z + ((x1*x2-a)^2-4b(x1+x2)) = 0;
  3. cleared-denominator abscissas N+ and N- satisfy the cleared quadratic
     and equal (x1-x2)^2 * x(P+) and (x1-x2)^2 * x(P-) mod p;
  4. Vieta sum/product equal 2P/(x1-x2)^2 and Q/(x1-x2)^2 mod p.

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
NUM_PAIRS = 50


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


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def semaev3(x1, x2, x3):
    return (
        pow((x1 - x2) % P, 2, P) * pow(x3, 2, P)
        - 2 * (((x1 + x2) % P) * ((x1 * x2 + A) % P) + 2 * B) * x3
        + (pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2))
    ) % P


def main():
    violations = 0
    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    f3_plus_ok = 0
    f3_minus_ok = 0
    quad_plus_ok = 0
    quad_minus_ok = 0
    cleared_plus_ok = 0
    cleared_minus_ok = 0
    distinct_roots_ok = 0
    vieta_ok = 0

    for idx in range(NUM_PAIRS):
        P1 = ec_mul_unreduced(det_scalar(f"T-8233:p1:{idx}"), G)
        salt = 0
        while True:
            P2 = ec_mul_unreduced(det_scalar(f"T-8233:p2:{idx}:{salt}"), G)
            salt += 1
            if P2 is None or P1 is None or P1[0] == P2[0]:
                continue
            Pplus = ec_add(P1, P2)
            Pminus = ec_add(P1, (P2[0], (-P2[1]) % P))
            if Pplus is not None and Pminus is not None:
                break
        x1, y1 = P1
        x2, y2 = P2
        xplus = Pplus[0]
        xminus = Pminus[0]

        if semaev3(x1, x2, xplus) == 0:
            f3_plus_ok += 1
        else:
            violations += 1
        if semaev3(x1, x2, xminus) == 0:
            f3_minus_ok += 1
        else:
            violations += 1

        dx2 = pow((x2 - x1) % P, 2, P)
        Pcoef = ((x1 + x2) * (x1 * x2 + A) + 2 * B) % P
        Qcoef = (pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2)) % P

        def quad(z):
            return (dx2 * z * z - 2 * Pcoef * z + Qcoef) % P

        if quad(xplus) == 0:
            quad_plus_ok += 1
        else:
            violations += 1
        if quad(xminus) == 0:
            quad_minus_ok += 1
        else:
            violations += 1

        Nplus = (pow((y2 - y1) % P, 2, P) - (x1 + x2) * dx2) % P
        Nminus = (pow((y2 + y1) % P, 2, P) - (x1 + x2) * dx2) % P
        if (
            Nplus == (dx2 * xplus) % P
            and (Nplus * Nplus - 2 * Pcoef * Nplus + dx2 * Qcoef) % P == 0
        ):
            cleared_plus_ok += 1
        else:
            violations += 1
        if (
            Nminus == (dx2 * xminus) % P
            and (Nminus * Nminus - 2 * Pcoef * Nminus + dx2 * Qcoef) % P == 0
        ):
            cleared_minus_ok += 1
        else:
            violations += 1

        if xplus != xminus:
            distinct_roots_ok += 1
        else:
            violations += 1

        inv_dx2 = pow(dx2, -1, P)
        if (
            (xplus + xminus) % P == (2 * Pcoef * inv_dx2) % P
            and (xplus * xminus) % P == (Qcoef * inv_dx2) % P
        ):
            vieta_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8233",
        "theorem": "ECDLP.R360.H2",
        "curve": "NIST P-256",
        "p_hex": hex(P),
        "pairs_tested": NUM_PAIRS,
        "f3_at_xplus_zero_ok": f3_plus_ok,
        "f3_at_xminus_zero_ok": f3_minus_ok,
        "quadratic_xplus_root_ok": quad_plus_ok,
        "quadratic_xminus_root_ok": quad_minus_ok,
        "cleared_Nplus_root_ok": cleared_plus_ok,
        "cleared_Nminus_root_ok": cleared_minus_ok,
        "distinct_root_pairs_ok": distinct_roots_ok,
        "vieta_sum_product_ok": vieta_ok,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and f3_plus_ok == NUM_PAIRS
            and f3_minus_ok == NUM_PAIRS
            and quad_plus_ok == NUM_PAIRS
            and quad_minus_ok == NUM_PAIRS
            and cleared_plus_ok == NUM_PAIRS
            and cleared_minus_ok == NUM_PAIRS
            and distinct_roots_ok == NUM_PAIRS
            and vieta_ok == NUM_PAIRS
        ),
    }
    print("T-8233 Semaev f3 group-law vanishing verifier on NIST P-256: 50 pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
