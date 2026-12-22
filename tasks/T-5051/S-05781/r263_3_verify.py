#!/usr/bin/env python3
"""Verify generalized affine nonce-relation (k2 = a*k1 + b) ECDSA key recovery on 25 secp256k1 keys."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P):
    k %= n
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

for i in range(25):
    d = h256(f"d-aff-{i}")
    k1 = h256(f"k1-aff-{i}")
    a = 6364136223846793005 + i  # LCG-style affine multiplier
    b = 1442695040888963407 + 7 * i
    k2 = (a * k1 + b) % n
    z1, z2 = h256(f"az1-{i}"), h256(f"az2-{i}")
    r1 = ec_mul(k1, G)[0] % n
    r2 = ec_mul(k2, G)[0] % n
    s1 = (pow(k1, -1, n) * (z1 + r1 * d)) % n
    s2 = (pow(k2, -1, n) * (z2 + r2 * d)) % n
    num = (s1 * z2 - a * s2 * z1 - b * s1 * s2) % n
    den = (a * r1 * s2 - r2 * s1) % n
    d_rec = (num * pow(den, -1, n)) % n
    assert d_rec == d, f"Affine recovery failed at i={i}"
print("PASS: 25/25 affine-correlated-nonce (LCG) ECDSA private-key recoveries verified on secp256k1")
