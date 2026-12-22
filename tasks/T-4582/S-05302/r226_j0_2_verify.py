#!/usr/bin/env python3
"""Self-contained verifier for j=0 Weierstrass chord secant identity, collinearity, and Vieta sum on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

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

rng = random.Random(226101)
for i in range(20):
    x1, y1 = ec_mul(rng.randrange(1, N), G)
    x2, y2 = ec_mul(rng.randrange(1, N), G)
    assert x1 != x2
    # 1. Chord secant identity
    assert ((y2 - y1) * (y2 + y1)) % P == ((x2 - x1) * (x2*x2 + x2*x1 + x1*x1)) % P
    # 2. Collinearity & Vieta sum
    lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    assert (lam * (x3 - x1) + y1) % P == (-y3) % P
    assert (lam * (x3 - x2) + y2) % P == (-y3) % P
    assert (x1 + x2 + x3) % P == (lam * lam) % P
    assert (y3 * y3 - (x3**3 + 7)) % P == 0

print("PASS: j=0 Weierstrass chord secant identity, collinearity, and Vieta sum verified on 20/20 secp256k1 point pairs.")
