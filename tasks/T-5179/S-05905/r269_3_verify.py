#!/usr/bin/env python3
"""Verify 2-of-n threshold Schnorr/FROST partial-signature aggregation on 20/20 secp256k1 instances."""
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

for i in range(20):
    s, a = h256(f"fr-s-{i}"), h256(f"fr-a-{i}")
    Q = ec_mul(s, G)
    x1, x2 = 1 + i, 50 + i
    sk1, sk2 = (s + a * x1) % n, (s + a * x2) % n
    Q1, Q2 = ec_mul(sk1, G), ec_mul(sk2, G)
    l1 = (x2 * pow(x2 - x1, -1, n)) % n
    l2 = (-x1 * pow(x2 - x1, -1, n)) % n
    assert ec_add(ec_mul(l1, Q1), ec_mul(l2, Q2)) == Q
    k1, k2, e = h256(f"fr-k1-{i}"), h256(f"fr-k2-{i}"), h256(f"fr-e-{i}")
    R1, R2 = ec_mul(k1, G), ec_mul(k2, G)
    s1 = (k1 + e * l1 * sk1) % n
    s2 = (k2 + e * l2 * sk2) % n
    assert ec_mul((s1 + s2) % n, G) == ec_add(ec_add(R1, R2), ec_mul(e, Q))
print("PASS: 20/20 256-bit secp256k1 2-of-n threshold Schnorr/FROST aggregations verified")
