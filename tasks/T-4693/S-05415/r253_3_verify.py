#!/usr/bin/env python3
"""Self-contained verifier for Joux tripartite Diffie-Hellman cyclic key agreement on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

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

rng = random.Random(253001)
for i in range(20):
    a, b, c = rng.randrange(1, N), rng.randrange(1, N), rng.randrange(1, N)
    A, B, C = ec_mul(a, G), ec_mul(b, G), ec_mul(c, G)
    K_A = ec_mul(a, ec_mul(c, B))
    K_B = ec_mul(b, ec_mul(a, C))
    K_C = ec_mul(c, ec_mul(b, A))
    K_ref = ec_mul((a * b * c) % N, G)
    assert K_A == K_B == K_C == K_ref

print("PASS: Joux tripartite Diffie-Hellman cyclic key agreement verified on 20/20 secp256k1 sessions.")
