#!/usr/bin/env python3
"""Self-contained verifier for 3-of-3 Shamir Lagrange interpolation and Feldman VSS on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

def ec_add(A, B):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

rng = random.Random(232001)
for i in range(20):
    s = rng.randrange(1, N)
    a1 = rng.randrange(1, N)
    a2 = rng.randrange(1, N)
    C0, C1, C2 = ec_mul(s, G), ec_mul(a1, G), ec_mul(a2, G)
    shares = [(x, (s + a1 * x + a2 * x * x) % N) for x in (1, 2, 3)]
    # 1. Scalar Lagrange at x=0: 3*y1 - 3*y2 + y3 == s mod N
    y1, y2, y3 = shares[0][1], shares[1][1], shares[2][1]
    assert (3 * y1 - 3 * y2 + y3) % N == s
    # 2. Exponent Lagrange: 3*(y1*G) - 3*(y2*G) + y3*G == s*G
    Y1, Y2, Y3 = ec_mul(y1, G), ec_mul(y2, G), ec_mul(y3, G)
    rec = ec_add(ec_add(ec_mul(3, Y1), ec_neg(ec_mul(3, Y2))), Y3)
    assert rec == C0
    # 3. Feldman VSS check for each x in {1,2,3}
    for x, yx in shares:
        assert ec_mul(yx, G) == ec_add(C0, ec_add(ec_mul(x, C1), ec_mul(x * x, C2)))

print("PASS: 3-of-3 Shamir Lagrange interpolation and Feldman VSS verified on 20/20 secp256k1 instances.")
