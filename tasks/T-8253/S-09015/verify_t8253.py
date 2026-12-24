#!/usr/bin/env python3
"""Pure-stdlib verification of RCB Algorithm 1 self-addition on NIST P-256.

For 50 deterministic points P = [k]G on NIST P-256, evaluates the complete
projective addition law of Renes--Costello--Batina (EUROCRYPT 2016,
Algorithm 1) on P + P with b3 = 3*b, and checks that the resulting projective
coordinates equal the standard affine doubling [2]P.  Also certifies the
P-256 generator order with an unreduced double-and-add ladder ([n]G = O and
[n-1]G = -G).
"""
import json
import random

# NIST P-256 (FIPS 186-4)
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


def inv(x, p=P):
    return pow(x % p, p - 2, p)


def affine_add(P1, P2):
    """Standard affine addition on y^2 = x^3 + a*x + b (None = infinity)."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return x3, y3


def affine_double(Pt):
    return affine_add(Pt, Pt)


def affine_mul(k, Pt):
    """Unreduced binary double-and-add ladder (no scalar reduction)."""
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = affine_add(R, Q)
        Q = affine_add(Q, Q)
        k >>= 1
    return R


def rcb_self_add(X1, Y1, Z1, a=A, b=B, p=P):
    """Algorithm 1 of Renes--Costello--Batina with P = Q, b3 = 3*b mod p."""
    t0 = X1 * X1 % p
    t1 = Y1 * Y1 % p
    t2 = Z1 * Z1 % p
    t3 = (X1 + Y1) * (X1 + Y1) % p
    t3 = (t3 - (t0 + t1)) % p
    t4 = (X1 + Z1) * (X1 + Z1) % p
    t4 = (t4 - (t0 + t2)) % p
    t5 = (Y1 + Z1) * (Y1 + Z1) % p
    t5 = (t5 - (t1 + t2)) % p
    b3 = 3 * b % p
    Z3a = (a * t4 + b3 * t2) % p
    X3a = (t1 - Z3a) % p
    Z3b = (t1 + Z3a) % p
    t1p = (t0 + t0 + t0 + a * t2) % p
    t4p = (b3 * t4 + a * (t0 - a * t2)) % p
    t0pp = t5 * t4p % p
    X3 = (t3 * X3a - t0pp) % p
    Z3 = (t5 * Z3b + t3 * t1p) % p
    return X3, Z3


def main():
    # Certify NIST P-256 generator order with genuinely unreduced ladders.
    inf_ok = affine_mul(N, (GX, GY)) is None
    ng = affine_mul(N - 1, (GX, GY))
    neg_ok = ng == (GX, (-GY) % P)
    gen_ok = (GY * GY - (GX ** 3 + A * GX + B)) % P == 0

    rng = random.Random(8253)
    matched = 0
    total = 50
    sample = []
    for i in range(total):
        k = rng.randrange(1, N)
        Pt = affine_mul(k, (GX, GY))
        x, y = Pt
        # Verify the point is on the curve.
        assert (y * y - (x ** 3 + A * x + B)) % P == 0
        # Random projective representative (lambda*x : lambda*y : lambda).
        lam = rng.randrange(1, P)
        X, Y, Z = lam * x % P, lam * y % P, lam
        # Verify homogeneous curve equation.
        assert (Y * Y * Z - (X ** 3 + A * X * Z * Z + B * Z ** 3)) % P == 0
        X3, Z3 = rcb_self_add(X, Y, Z)
        # Compare projectively against affine doubling of P.
        x2, y2 = affine_double(Pt)
        # Compute Y3 by running the complete RCB addition too.
        # Recompute Y3 exactly from Algorithm 1 for the two-coordinate check.
        t0 = X * X % P
        t1 = Y * Y % P
        t2 = Z * Z % P
        t3 = ((X + Y) * (X + Y) - (t0 + t1)) % P
        t4 = ((X + Z) * (X + Z) - (t0 + t2)) % P
        t5 = ((Y + Z) * (Y + Z) - (t1 + t2)) % P
        b3 = 3 * B % P
        Z3a = (A * t4 + b3 * t2) % P
        X3a = (t1 - Z3a) % P
        Z3b = (t1 + Z3a) % P
        Y3 = (X3a * Z3b) % P
        t1p = (3 * t0 + A * t2) % P
        t4p = (b3 * t4 + A * (t0 - A * t2)) % P
        Y3 = (Y3 + t1p * t4p) % P
        # X3*Z3 should equal affine x2 * Z3^2 and y2 * Z3 ... projectively:
        ok_x = (x2 * Z3 - X3) % P == 0
        ok_y = (y2 * Z3 - Y3) % P == 0
        if ok_x and ok_y and Z3 != 0:
            matched += 1
        if i < 5:
            sample.append({"k": hex(k), "x_ok": ok_x, "y_ok": ok_y})
        # Also check the two formal Lean identities over F_p.
        assert Z3 == (8 * pow(Y, 3, P) * Z) % P
        assert (X3 * Z - 2 * Y * ((pow(X * X - A * Z * Z, 2, P) - 8 * B * X * pow(Z, 3, P)) % P)) % P == 0

    result = {
        "ok": matched == total and gen_ok and inf_ok and neg_ok,
        "curve": "NIST P-256",
        "matched": matched,
        "total": total,
        "generator_order_certified": bool(inf_ok and neg_ok and gen_ok),
        "sample": sample,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
