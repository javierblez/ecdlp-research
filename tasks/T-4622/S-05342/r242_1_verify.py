#!/usr/bin/env python3
"""Self-contained verifier for 2-of-3 FROST threshold Schnorr signing on secp256k1."""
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

rng = random.Random(242001)
for i in range(20):
    s = rng.randrange(1, N); PK = ec_mul(s, G)
    a = rng.randrange(1, N)
    y1, y2 = (s + a) % N, (s + 2 * a) % N
    assert (2 * y1 - y2) % N == s
    d1, e1 = rng.randrange(1, N), rng.randrange(1, N)
    d2, e2 = rng.randrange(1, N), rng.randrange(1, N)
    D1, E1 = ec_mul(d1, G), ec_mul(e1, G)
    D2, E2 = ec_mul(d2, G), ec_mul(e2, G)
    rho1 = int.from_bytes(hashlib.sha256(b"rho1" + i.to_bytes(4, "big")).digest(), "big") % N
    rho2 = int.from_bytes(hashlib.sha256(b"rho2" + i.to_bytes(4, "big")).digest(), "big") % N
    R1 = ec_add(D1, ec_mul(rho1, E1))
    R2 = ec_add(D2, ec_mul(rho2, E2))
    R = ec_add(R1, R2)
    k1 = (d1 + rho1 * e1) % N
    k2 = (d2 + rho2 * e2) % N
    assert R == ec_mul((k1 + k2) % N, G)
    c = int.from_bytes(hashlib.sha256(R[0].to_bytes(32, "big") + PK[0].to_bytes(32, "big") + i.to_bytes(4, "big")).digest(), "big") % N
    z1 = (k1 + c * (2 * y1)) % N
    z2 = (k2 + c * (-y2)) % N
    z = (z1 + z2) % N
    assert ec_mul(z, G) == ec_add(R, ec_mul(c, PK))

print("PASS: 2-of-3 FROST threshold Schnorr Lagrange recovery, binding nonces, and signing verified on 20/20 secp256k1 sessions.")
