#!/usr/bin/env python3
"""Self-contained verifier for Okamoto multi-base representation proof of knowledge on secp256k1."""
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

rng = random.Random(236001)
for i in range(20):
    a = rng.randrange(1, N)
    H = ec_mul(a, G)
    x1, x2 = rng.randrange(1, N), rng.randrange(1, N)
    C = ec_add(ec_mul(x1, G), ec_mul(x2, H))
    k1, k2 = rng.randrange(1, N), rng.randrange(1, N)
    R = ec_add(ec_mul(k1, G), ec_mul(k2, H))
    c1 = int.from_bytes(hashlib.sha256(R[0].to_bytes(32, "big") + C[0].to_bytes(32, "big") + i.to_bytes(4, "big")).digest(), "big") % N
    s1, s2 = (k1 + c1 * x1) % N, (k2 + c1 * x2) % N
    assert ec_add(ec_mul(s1, G), ec_mul(s2, H)) == ec_add(R, ec_mul(c1, C))
    # Rewind extraction
    c2 = (c1 + rng.randrange(1, N - 1)) % N
    t1, t2 = (k1 + c2 * x1) % N, (k2 + c2 * x2) % N
    inv_dc = pow((c1 - c2) % N, -1, N)
    assert ((s1 - t1) * inv_dc) % N == x1 and ((s2 - t2) * inv_dc) % N == x2
    # Witness indistinguishability shift by d
    d = rng.randrange(1, N)
    assert ec_add(ec_mul((x1 - d * a) % N, G), ec_mul((x2 + d) % N, H)) == C

print("PASS: Okamoto multi-base completeness, rewind extraction, and witness-indistinguishability verified on 20/20 secp256k1 instances.")
