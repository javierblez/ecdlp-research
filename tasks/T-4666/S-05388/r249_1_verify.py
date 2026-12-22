#!/usr/bin/env python3
"""Self-contained verifier for CDH-to-Square-CDH polarization and CDH random self-reducibility on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
INV2 = pow(2, -1, N)

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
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

rng = random.Random(249001)
for i in range(20):
    x, y = rng.randrange(1, N), rng.randrange(1, N)
    X, Y = ec_mul(x, G), ec_mul(y, G)
    XY = ec_mul((x * y) % N, G)
    # 1. Square-CDH oracle polarization
    sq_sum = ec_mul(pow(x + y, 2, N), G)
    sq_x = ec_mul(pow(x, 2, N), G)
    sq_y = ec_mul(pow(y, 2, N), G)
    diff = ec_add(ec_add(sq_sum, ec_neg(sq_x)), ec_neg(sq_y))
    assert ec_mul(INV2, diff) == XY
    # 2. Random self-reducibility
    r1, r2 = rng.randrange(1, N), rng.randrange(1, N)
    CDH_rand = ec_mul(((x + r1) * (y + r2)) % N, G)
    rec = ec_add(ec_add(ec_add(CDH_rand, ec_neg(ec_mul(r2, X))), ec_neg(ec_mul(r1, Y))), ec_neg(ec_mul((r1 * r2) % N, G)))
    assert rec == XY

print("PASS: CDH-to-Square-CDH polarization and random self-reducibility verified on 20/20 secp256k1 instances.")
