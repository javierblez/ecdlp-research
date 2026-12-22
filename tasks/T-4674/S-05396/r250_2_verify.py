#!/usr/bin/env python3
"""Self-contained verifier for ECDSA nonce-reuse key recovery (both direct and via k) on 20/20 256-bit secp256k1 instances."""
import hashlib, random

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

rng = random.Random(250001)
for i in range(20):
    d = rng.randrange(1, N); PK = ec_mul(d, G)
    k = rng.randrange(1, N); K = ec_mul(k, G)
    r = K[0] % N
    z1 = int.from_bytes(hashlib.sha256(f"m1-{i}".encode()).digest(), "big") % N
    z2 = int.from_bytes(hashlib.sha256(f"m2-{i}".encode()).digest(), "big") % N
    kinv = pow(k, -1, N)
    s1 = (kinv * (z1 + r * d)) % N
    s2 = (kinv * (z2 + r * d)) % N
    # 1. Recover k
    k_rec = ((z1 - z2) * pow((s1 - s2) % N, -1, N)) % N
    assert k_rec == k
    # 2. Direct private-key extraction without computing k
    d_rec = ((s2 * z1 - s1 * z2) * pow((r * (s1 - s2)) % N, -1, N)) % N
    assert d_rec == d and ec_mul(d_rec, G) == PK

print("PASS: ECDSA nonce-reuse nonce recovery and direct private-key extraction verified on 20/20 256-bit secp256k1 instances.")
