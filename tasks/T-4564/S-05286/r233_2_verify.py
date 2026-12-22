#!/usr/bin/env python3
"""Self-contained verifier for 2-of-2 additive threshold ElGamal encryption, decryption, and homomorphism on secp256k1."""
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

rng = random.Random(233001)
for i in range(20):
    x1, x2 = rng.randrange(1, N), rng.randrange(1, N)
    PK = ec_add(ec_mul(x1, G), ec_mul(x2, G))
    M1 = ec_mul(rng.randrange(1, N), G)
    M2 = ec_mul(rng.randrange(1, N), G)
    r1, r2 = rng.randrange(1, N), rng.randrange(1, N)
    C1 = (ec_mul(r1, G), ec_add(M1, ec_mul(r1, PK)))
    C2 = (ec_mul(r2, G), ec_add(M2, ec_mul(r2, PK)))
    # 1. Partial DH split
    D1 = ec_mul(x1, C1[0])
    D2 = ec_mul(x2, C1[0])
    assert ec_mul(r1, PK) == ec_add(D1, D2)
    # 2. Threshold decryption recovers M1
    M1_rec = ec_add(ec_add(C1[1], ec_neg(D1)), ec_neg(D2))
    assert M1_rec == M1
    # 3. Homomorphic ciphertext addition
    C_sum = (ec_add(C1[0], C2[0]), ec_add(C1[1], C2[1]))
    assert C_sum[0] == ec_mul((r1 + r2) % N, G)
    assert C_sum[1] == ec_add(ec_add(M1, M2), ec_mul((r1 + r2) % N, PK))

print("PASS: 2-of-2 additive threshold ElGamal DH split, decryption, and homomorphism verified on 20/20 secp256k1 instances.")
