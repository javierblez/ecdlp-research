#!/usr/bin/env python3
"""Verify 20/20 256-bit secp256k1 Okamoto special-soundness witness extractions."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G1 = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

G2 = ec_mul(h256("oka-G2-sd"), G1)
for i in range(20):
    x1, x2 = h256(f"os-x1-{i}"), h256(f"os-x2-{i}")
    r1, r2 = h256(f"os-r1-{i}"), h256(f"os-r2-{i}")
    c1, c2 = h256(f"os-c1-{i}"), h256(f"os-c2-{i}")
    Q = ec_add(ec_mul(x1, G1), ec_mul(x2, G2))
    s1a, s2a = (r1 + c1 * x1) % n, (r2 + c1 * x2) % n
    s1b, s2b = (r1 + c2 * x1) % n, (r2 + c2 * x2) % n
    assert ec_add(ec_mul(s1a - s1b, G1), ec_mul(s2a - s2b, G2)) == ec_mul(c1 - c2, Q)
    inv = pow(c1 - c2, -1, n)
    w1, w2 = ((s1a - s1b) * inv) % n, ((s2a - s2b) * inv) % n
    assert w1 == x1 and w2 == x2
print("PASS: 20/20 256-bit secp256k1 Okamoto special-soundness witness extractions verified")
