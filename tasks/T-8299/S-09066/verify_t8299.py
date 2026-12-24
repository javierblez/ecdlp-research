#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8299 (ECDLP.R398J0.H2):
madd-2007-bl exact curve preservation Y^2 = X^3 + b*Z^6 on j = 0 curves.

Over secp256k1 (named curve required by the task; a = 0, b = 7):
  1. certifies basepoint G on curve, unreduced [n]G = O and [n-1]G = -G;
  2. precomputes an affine fixed-base table {G, 2G, ..., 15G} (w = 4);
  3. across 30 deterministic full-range scalars computes [k]G by fixed-base
     base-16 windowed scalar multiplication using only Jacobian doublings and
     madd-2007-bl mixed additions with the affine table, checking the H2
     Jacobian curve equation Y^2 = X^3 + 7*Z^6 after every mixed addition and
     comparing the final affine point to unreduced binary double-and-add.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Scalar arithmetic only;
no o(sqrt(r)) general ECDLP or cryptographic security claim.
"""
import hashlib
import json

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
WINDOW = 4
TABLE_SIZE = 1 << WINDOW
NUM_SCALARS = 30


def on_curve_aff(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add_aff(acc, cur)
        cur = ec_add_aff(cur, cur)
        k >>= 1
    return acc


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
    M = (3 * XX) % P  # secp256k1 a = 0
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * YYYY) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def madd_2007_bl(Pt, Qaff):
    """madd-2007-bl mixed addition of Jacobian Pt and affine Qaff (Z2 = 1).
    Returns None for the point at infinity / inverse case."""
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
    if H == 0:
        if (S2 - Y1) % P == 0:
            return jac_dbl(Pt)
        return None
    HH = (H * H) % P
    I = (4 * HH) % P
    J = (H * I) % P
    r = (2 * (S2 - Y1)) % P
    V = (X1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P
    ZH = (Z1 + H) % P
    Z3 = (ZH * ZH - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def on_jac(Pt):
    if Pt is None:
        return True
    X, Y, Z = Pt
    return (Y * Y - (X * X * X + B * pow(Z, 6, P))) % P == 0


def jac_to_aff(Pt):
    if Pt is None:
        return None
    X, Y, Z = Pt
    if Z == 0:
        return None
    Zinv = pow(Z, -1, P)
    Zinv2 = (Zinv * Zinv) % P
    Zinv3 = (Zinv2 * Zinv) % P
    return ((X * Zinv2) % P, (Y * Zinv3) % P)


def det_scalar(idx):
    h = hashlib.sha256(f"T-8299:scalar:{idx}".encode("ascii")).digest()
    return 1 + (int.from_bytes(h, "big") % (N - 1))


def main():
    violations = 0
    g_ok = on_curve_aff(G)
    nG_O = ec_mul_unreduced(N, G) is None
    nm1G_negG = ec_mul_unreduced(N - 1, G) == (GX, (-GY) % P)
    if not (g_ok and nG_O and nm1G_negG):
        violations += 1

    # Affine fixed-base precomputation table {[d]G : d = 0..15}.
    table = [None, G]
    cur = G
    for d in range(2, TABLE_SIZE):
        cur = ec_add_aff(cur, G)
        table.append(cur)
    table_ok = sum(1 for d in range(1, TABLE_SIZE) if on_curve_aff(table[d]))
    if table_ok != TABLE_SIZE - 1:
        violations += 1

    matches = 0
    madd_calls = 0
    h2_ok = 0
    h2_total = 0
    for idx in range(NUM_SCALARS):
        k = det_scalar(idx)
        ref = ec_mul_unreduced(k, G)
        acc = None
        for shift in range(252, -1, -WINDOW):
            if acc is not None:
                for _ in range(WINDOW):
                    acc = jac_dbl(acc)
            digit = (k >> shift) & (TABLE_SIZE - 1)
            if digit != 0:
                if acc is None:
                    acc = (table[digit][0], table[digit][1], 1)
                else:
                    acc = madd_2007_bl(acc, table[digit])
                    madd_calls += 1
                    h2_total += 1
                    if on_jac(acc):
                        h2_ok += 1
                    else:
                        violations += 1
        got = jac_to_aff(acc)
        if got == ref:
            matches += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8299",
        "theorem": "ECDLP.R398J0.H2",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "window_width": WINDOW,
        "table_entries": TABLE_SIZE,
        "table_affine_points_on_curve": table_ok,
        "scalars_tested": NUM_SCALARS,
        "scalars_matching_unreduced_reference": matches,
        "basepoint_on_curve": g_ok,
        "basepoint_unreduced_nG_is_O": nG_O,
        "basepoint_unreduced_nm1G_is_negG": nm1G_negG,
        "total_madd_calls": madd_calls,
        "h2_jacobian_curve_checks_ok": h2_ok,
        "h2_jacobian_curve_checks_total": h2_total,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and matches == NUM_SCALARS
            and h2_ok == h2_total
            and table_ok == TABLE_SIZE - 1
        ),
    }
    print("T-8299 madd-2007-bl fixed-base windowed verifier on secp256k1: 30 scalars.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
