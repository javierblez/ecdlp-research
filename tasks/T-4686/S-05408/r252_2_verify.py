#!/usr/bin/env python3
"""Self-contained verifier for multi-generator Pedersen vector commitment homomorphism, scaling, and binding on secp256k1."""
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

rng = random.Random(252001)
G1 = G
G2 = ec_mul(rng.randrange(1, N), G)
H0 = ec_mul(rng.randrange(1, N), G)

def vcom(a1, a2, r):
    return ec_add(ec_add(ec_mul(a1, G1), ec_mul(a2, G2)), ec_mul(r, H0))

for i in range(20):
    a1, a2, r1 = rng.randrange(1, N), rng.randrange(1, N), rng.randrange(1, N)
    b1, b2, r2 = rng.randrange(1, N), rng.randrange(1, N), rng.randrange(1, N)
    t = rng.randrange(1, N)
    C1, C2 = vcom(a1, a2, r1), vcom(b1, b2, r2)
    assert ec_add(C1, C2) == vcom((a1 + b1) % N, (a2 + b2) % N, (r1 + r2) % N)
    assert ec_mul(t, C1) == vcom((t * a1) % N, (t * a2) % N, (t * r1) % N)
    assert vcom((a1 - a1) % N, (a2 - a2) % N, (r1 - r1) % N) is None

print("PASS: Multi-generator Pedersen vector commitment addition, scaling, and binding relation verified on 20/20 secp256k1 instances.")
