#!/usr/bin/env python3
"""Self-contained verifier for Chaum-Pedersen DLEQ completeness, randomized batch verification, and extraction on secp256k1."""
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

rng = random.Random(227001)
H0 = ec_mul(0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF, G)

for i in range(20):
    x = rng.randrange(1, N)
    k = rng.randrange(1, N)
    X1 = ec_mul(x, G)
    X2 = ec_mul(x, H0)
    R1 = ec_mul(k, G)
    R2 = ec_mul(k, H0)
    c = int.from_bytes(hashlib.sha256(
        R1[0].to_bytes(32, "big") + R2[0].to_bytes(32, "big") + i.to_bytes(4, "big")
    ).digest(), "big") % N
    s = (k - c * x) % N
    assert ec_add(ec_mul(s, G), ec_mul(c, X1)) == R1
    assert ec_add(ec_mul(s, H0), ec_mul(c, X2)) == R2
    # Randomized batch verification with scalar t
    t = rng.randrange(1, N)
    lhs = ec_add(ec_mul(s, ec_add(G, ec_mul(t, H0))), ec_mul(c, ec_add(X1, ec_mul(t, X2))))
    rhs = ec_add(R1, ec_mul(t, R2))
    assert lhs == rhs
    # Rewind extraction
    c2 = (c + rng.randrange(1, N - 1)) % N
    s2 = (k - c2 * x) % N
    assert ((s - s2) * pow((c2 - c) % N, -1, N)) % N == x

print("PASS: Chaum-Pedersen DLEQ completeness, randomized batch verification, and extraction verified on 20/20 secp256k1 instances.")
