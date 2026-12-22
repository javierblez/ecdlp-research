#!/usr/bin/env python3
"""Self-contained verifier for 2-party MuSig key aggregation, signing, and rewind extraction on secp256k1."""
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

rng = random.Random(231001)
for i in range(20):
    x1, x2 = rng.randrange(1, N), rng.randrange(1, N)
    P1, P2 = ec_mul(x1, G), ec_mul(x2, G)
    L = P1[0].to_bytes(32, "big") + P2[0].to_bytes(32, "big")
    a1 = int.from_bytes(hashlib.sha256(b"agg1" + L).digest(), "big") % N
    a2 = int.from_bytes(hashlib.sha256(b"agg2" + L).digest(), "big") % N
    X_agg = ec_add(ec_mul(a1, P1), ec_mul(a2, P2))
    x_agg = (a1 * x1 + a2 * x2) % N
    assert X_agg == ec_mul(x_agg, G)
    k1, k2 = rng.randrange(1, N), rng.randrange(1, N)
    R = ec_add(ec_mul(k1, G), ec_mul(k2, G))
    c = int.from_bytes(hashlib.sha256(R[0].to_bytes(32, "big") + X_agg[0].to_bytes(32, "big") + i.to_bytes(4, "big")).digest(), "big") % N
    s1 = (k1 + c * a1 * x1) % N
    s2 = (k2 + c * a2 * x2) % N
    s = (s1 + s2) % N
    assert ec_mul(s, G) == ec_add(R, ec_mul(c, X_agg))
    # Rewind extraction of aggregate secret x_agg
    c_alt = (c + rng.randrange(1, N - 1)) % N
    s_alt = (k1 + k2 + c_alt * x_agg) % N
    assert ((s - s_alt) * pow((c - c_alt) % N, -1, N)) % N == x_agg

print("PASS: 2-party MuSig key aggregation, signing, and rewind extraction verified on 20/20 secp256k1 instances.")
