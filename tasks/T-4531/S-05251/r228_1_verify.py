#!/usr/bin/env python3
"""Self-contained verifier for Zheng elliptic-curve signcryption/unsigncryption on secp256k1."""
import hashlib, random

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

rng = random.Random(228001)
for i in range(20):
    dA = rng.randrange(1, N)
    dB = rng.randrange(1, N)
    PA = ec_mul(dA, G)
    PB = ec_mul(dB, G)
    x = rng.randrange(1, N)
    K_sender = ec_mul(x, PB)
    r = int.from_bytes(hashlib.sha256(K_sender[0].to_bytes(32, "big") + f"msg-{i}".encode()).digest(), "big") % N
    s = (x * pow((r + dA) % N, -1, N)) % N
    # Receiver unsigncrypts using s, r, PA, dB
    X_rec = ec_mul(s, ec_add(ec_mul(r, G), PA))
    assert X_rec == ec_mul(x, G)
    K_recip = ec_mul(dB, X_rec)
    assert K_recip == K_sender
    K_direct = ec_mul((dB * s) % N, ec_add(ec_mul(r, G), PA))
    assert K_direct == ec_mul((x * dB) % N, G)

print("PASS: Zheng elliptic-curve signcryption/unsigncryption key recovery verified on 20/20 secp256k1 instances.")
