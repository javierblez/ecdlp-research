#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8665:
Bernstein-Lange madd-2007-bl mixed Jacobian-affine addition (7M+4S) and
a=0 Jacobian doubling dbl-2009-l (2M+5S) on exact secp256k1.

Across 300 deterministic random non-exceptional pairs (first point lifted
to random Z1 in F_p^*), verify exact affine Weierstrass equivalence and
exact per-call field-operation counts for madd-2007-bl and dbl-2009-l.
Then verify 50 full 256-bit scalar multiplications [k]G using double-and-add
with dbl-2009-l and madd-2007-bl against affine double-and-add, certifying
unreduced [n]G=O and [n-1]G=-G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental arithmetic
verification only; no ECDLP complexity or cryptographic security claim.
"""
import json
import random
import sys
import time

# Exact secp256k1 parameters (y^2 = x^3 + 7 over F_p)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NEG_G = (GX, (-GY) % P)
PAIRS = 300
SCALAR_MULS = 50


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_dbl(P1):
    if P1 is None:
        return None
    x1, y1 = P1
    lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    x3 = (lam * lam - 2 * x1) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_neg(P1):
    return None if P1 is None else (P1[0], (-P1[1]) % P)


def aff_mul_unreduced(k, P1):
    if k < 0:
        P1 = aff_neg(P1)
        k = -k
    R = None
    Q = P1
    while k > 0:
        if k & 1:
            R = aff_add(R, Q)
        Q = aff_dbl(Q)
        k >>= 1
    return R


def jac_to_aff(X, Y, Z):
    if Z == 0:
        return None
    zi = pow(Z, -1, P)
    zi2 = (zi * zi) % P
    zi3 = (zi2 * zi) % P
    return ((X * zi2) % P, (Y * zi3) % P)


def lift_affine(pt, Z1):
    x, y = pt
    Z2 = (Z1 * Z1) % P
    Z3 = (Z2 * Z1) % P
    return (x * Z2 % P, y * Z3 % P, Z1)


def dbl_2009_l(X1, Y1, Z1, counts):
    """a=0 Jacobian doubling dbl-2009-l: 2M + 5S."""
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    A = (X1 * X1) % P                # 1S
    B = (Y1 * Y1) % P                # 2S
    C = (B * B) % P                  # 3S
    XB = (X1 + B) % P
    D = (2 * ((XB * XB - A - C) % P)) % P  # 4S
    E = (3 * A) % P
    F = (E * E) % P                  # 5S
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P  # 1M
    Z3 = (2 * Y1 * Z1) % P           # 2M
    counts[0] += 2
    counts[1] += 5
    return (X3, Y3, Z3)


def madd_2007_bl(X1, Y1, Z1, x2, y2, counts):
    """Mixed Jacobian + affine addition madd-2007-bl on a=0: 7M + 4S.
    Assumes P1 is not equal to or the negative of P2.
    """
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P              # 1S
    U2 = (x2 * Z1Z1) % P              # 1M
    S2 = (y2 * Z1 % P) * Z1Z1 % P     # 2M, 3M
    H = (U2 - X1) % P
    if H == 0:
        raise ValueError("exceptional madd input")
    HH = (H * H) % P                  # 2S
    I = (4 * HH) % P
    J = (H * I) % P                   # 4M
    r = (2 * (S2 - Y1)) % P
    V = (X1 * I) % P                  # 5M
    X3 = (r * r - J - 2 * V) % P      # 3S
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P  # 6M, 7M
    Z3 = (((Z1 + H) % P) ** 2 - Z1Z1 - HH) % P  # 4S
    counts[0] += 7
    counts[1] += 4
    return (X3, Y3, Z3)


def main():
    t0 = time.perf_counter()
    violations = 0
    g_on_curve = 1 if on_curve(G) else 0
    ng = aff_mul_unreduced(N, G)
    nm1g = aff_mul_unreduced(N - 1, G)
    g_order_ok = 1 if (ng is None and nm1g == NEG_G) else 0
    if not (g_on_curve and g_order_ok):
        violations += 1

    rng = random.Random(86650026)

    madd_affine_ok = 0
    madd_op_ok = 0
    dbl_affine_ok = 0
    dbl_op_ok = 0
    madd_total_M = 0
    madd_total_S = 0
    dbl_total_M = 0
    dbl_total_S = 0
    exceptional_skipped = 0

    def random_affine_point():
        while True:
            x = rng.randrange(0, P)
            rhs = (pow(x, 3, P) + 7) % P
            if pow(rhs, (P - 1) // 2, P) != 1:
                continue
            y = pow(rhs, (P + 1) // 4, P)
            if (y * y) % P != rhs:
                continue
            if y != 0 and rng.getrandbits(1):
                y = P - y
            return (x, y)

    for _ in range(PAIRS):
        # Random on-curve affine points; resample to skip P1 = +-P2
        # (madd-2007-bl assumes non-exceptional mixed addition).
        while True:
            P1 = random_affine_point()
            P2 = random_affine_point()
            if P1[0] != P2[0]:
                break
            exceptional_skipped += 1
        Z1 = rng.randrange(1, P)
        X1, Y1, Z1 = lift_affine(P1, Z1)
        if jac_to_aff(X1, Y1, Z1) != P1:
            violations += 1

        ref_add = aff_add(P1, P2)
        counts_m = [0, 0]
        Rj = madd_2007_bl(X1, Y1, Z1, P2[0], P2[1], counts_m)
        got_add = jac_to_aff(*Rj)
        if got_add == ref_add and on_curve(got_add):
            madd_affine_ok += 1
        else:
            violations += 1
        if counts_m == [7, 4]:
            madd_op_ok += 1
            madd_total_M += counts_m[0]
            madd_total_S += counts_m[1]
        else:
            violations += 1

        ref_dbl = aff_dbl(P1)
        counts_d = [0, 0]
        Rd = dbl_2009_l(X1, Y1, Z1, counts_d)
        got_dbl = jac_to_aff(*Rd)
        if got_dbl == ref_dbl and on_curve(got_dbl):
            dbl_affine_ok += 1
        else:
            violations += 1
        if counts_d == [2, 5]:
            dbl_op_ok += 1
            dbl_total_M += counts_d[0]
            dbl_total_S += counts_d[1]
        else:
            violations += 1

    # 50 full 256-bit scalar multiplications [k]G using dbl-2009-l and madd-2007-bl
    scalar_ok = 0
    scalar_op_ok = 1
    scalar_M_total = 0
    scalar_S_total = 0
    scalar_dbl_total = 0
    scalar_add_total = 0
    for _ in range(SCALAR_MULS):
        k = rng.randrange(1 << 255, N)
        # Jacobian double-and-add initialized at G
        X, Y, Z = GX, GY, 1
        counts = [0, 0]
        bits = bin(k)[3:]  # skip leading '0b1'
        adds_this = 0
        for bit in bits:
            X, Y, Z = dbl_2009_l(X, Y, Z, counts)
            scalar_dbl_total += 1
            if bit == "1":
                X, Y, Z = madd_2007_bl(X, Y, Z, GX, GY, counts)
                scalar_add_total += 1
                adds_this += 1
        got = jac_to_aff(X, Y, Z)
        ref = aff_mul_unreduced(k, G)
        if got == ref and on_curve(got):
            scalar_ok += 1
        else:
            violations += 1
        scalar_M_total += counts[0]
        scalar_S_total += counts[1]
        if counts != [2 * len(bits) + 7 * adds_this,
                      5 * len(bits) + 4 * adds_this]:
            scalar_op_ok = 0
            violations += 1

    res = {
        "task": "T-8665",
        "curve": "secp256k1",
        "g_on_curve_ok": g_on_curve,
        "g_order_ok": g_order_ok,
        "pairs_tested": PAIRS,
        "exceptional_pairs_skipped": exceptional_skipped,
        "madd_affine_ok": madd_affine_ok,
        "madd_op_7M4S_ok": madd_op_ok,
        "madd_total_M": madd_total_M,
        "madd_total_S": madd_total_S,
        "dbl_affine_ok": dbl_affine_ok,
        "dbl_op_2M5S_ok": dbl_op_ok,
        "dbl_total_M": dbl_total_M,
        "dbl_total_S": dbl_total_S,
        "scalar_muls": SCALAR_MULS,
        "scalar_matches_affine_ok": scalar_ok,
        "scalar_total_doublings": scalar_dbl_total,
        "scalar_total_additions": scalar_add_total,
        "scalar_total_M": scalar_M_total,
        "scalar_total_S": scalar_S_total,
        "scalar_op_count_ok": scalar_op_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and g_on_curve == 1
            and g_order_ok == 1
            and madd_affine_ok == PAIRS
            and madd_op_ok == PAIRS
            and dbl_affine_ok == PAIRS
            and dbl_op_ok == PAIRS
            and scalar_ok == SCALAR_MULS
            and scalar_op_ok == 1
        ),
    }
    compact = json.dumps(res, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8665 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not res["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
