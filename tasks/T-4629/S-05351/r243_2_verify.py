#!/usr/bin/env python3
"""Self-contained verifier for ECDSA signing, normalized verification, and randomized batch verification on secp256k1."""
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

rng = random.Random(243001)
for i in range(20):
    d1, d2 = rng.randrange(1, N), rng.randrange(1, N)
    P1, P2 = ec_mul(d1, G), ec_mul(d2, G)
    k1, k2 = rng.randrange(1, N), rng.randrange(1, N)
    R1, R2 = ec_mul(k1, G), ec_mul(k2, G)
    r1, r2 = R1[0] % N, R2[0] % N
    z1 = int.from_bytes(hashlib.sha256(f"ecdsa1-{i}".encode()).digest(), "big") % N
    z2 = int.from_bytes(hashlib.sha256(f"ecdsa2-{i}".encode()).digest(), "big") % N
    s1 = (pow(k1, -1, N) * (z1 + r1 * d1)) % N
    s2 = (pow(k2, -1, N) * (z2 + r2 * d2)) % N
    # 1. Cleared-denominator check
    assert ec_mul(s1, R1) == ec_add(ec_mul(z1, G), ec_mul(r1, P1))
    # 2. Normalized ECDSA check
    s1_inv = pow(s1, -1, N)
    assert ec_add(ec_mul((z1 * s1_inv) % N, G), ec_mul((r1 * s1_inv) % N, P1)) == R1
    # 3. Randomized 2-signature batch check
    t = rng.randrange(1, N)
    lhs = ec_add(ec_mul(s1, R1), ec_mul((t * s2) % N, R2))
    rhs = ec_add(ec_add(ec_mul((z1 + t * z2) % N, G), ec_mul(r1, P1)), ec_mul((t * r2) % N, P2))
    assert lhs == rhs

print("PASS: ECDSA cleared, normalized, and randomized 2-signature batch verification passed on 20/20 secp256k1 pairs.")
