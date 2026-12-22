#!/usr/bin/env python3
"""Self-contained verifier for MQV implicit-certificate authenticated ECDH key agreement on secp256k1."""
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

rng = random.Random(229001)
HALF = 1 << 128

for i in range(20):
    dA = rng.randrange(1, N); PA = ec_mul(dA, G)
    dB = rng.randrange(1, N); PB = ec_mul(dB, G)
    rA = rng.randrange(1, N); RA = ec_mul(rA, G)
    rB = rng.randrange(1, N); RB = ec_mul(rB, G)
    eA = (RA[0] % HALF) | HALF
    eB = (RB[0] % HALF) | HALF
    sA = (rA + eA * dA) % N
    sB = (rB + eB * dB) % N
    KA = ec_mul(sA, ec_add(RB, ec_mul(eB, PB)))
    KB = ec_mul(sB, ec_add(RA, ec_mul(eA, PA)))
    K_direct = ec_mul((sA * sB) % N, G)
    assert KA == KB == K_direct

print("PASS: MQV implicit-certificate authenticated ECDH key agreement verified on 20/20 secp256k1 sessions.")
