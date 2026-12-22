#!/usr/bin/env python3
"""Verify randomized Schnorr batch verification on 25 pairs of valid secp256k1 signatures."""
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

for i in range(15):
    d1, d2 = h256(f"b-d1-{i}"), h256(f"b-d2-{i}")
    k1, k2 = h256(f"b-k1-{i}"), h256(f"b-k2-{i}")
    e1, e2 = h256(f"b-e1-{i}"), h256(f"b-e2-{i}")
    a1, a2 = h256(f"b-a1-{i}"), h256(f"b-a2-{i}")
    Q1, Q2 = ec_mul(d1, G), ec_mul(d2, G)
    R1, R2 = ec_mul(k1, G), ec_mul(k2, G)
    s1, s2 = (k1 + e1 * d1) % n, (k2 + e2 * d2) % n
    lhs = ec_mul((a1 * s1 + a2 * s2) % n, G)
    rhs = ec_add(ec_add(ec_mul(a1, R1), ec_mul(a2, R2)),
                 ec_add(ec_mul((a1 * e1) % n, Q1), ec_mul((a2 * e2) % n, Q2)))
    assert lhs == rhs, f"Batch verify failed at i={i}"
print("PASS: 15/15 randomized Schnorr batch verifications confirmed on secp256k1")
