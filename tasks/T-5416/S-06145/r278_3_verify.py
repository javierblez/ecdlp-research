#!/usr/bin/env python3
"""Verify 20/20 256-bit secp256k1 randomized dual-base LSAG verification batchings."""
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

H_gen = ec_mul(h256("lsag-H-bat"), G)
for i in range(20):
    d, r, c, a = h256(f"lb-d-{i}"), h256(f"lb-r-{i}"), h256(f"lb-c-{i}"), h256(f"lb-a-{i}")
    Q, I = ec_mul(d, G), ec_mul(d, H_gen)
    s = (r - c * d) % n
    L, R = ec_mul(r, G), ec_mul(r, H_gen)
    lhs = ec_add(ec_mul(s, ec_add(G, ec_mul(a, H_gen))), ec_mul(c, ec_add(Q, ec_mul(a, I))))
    rhs = ec_add(L, ec_mul(a, R))
    assert lhs == rhs
print("PASS: 20/20 256-bit secp256k1 randomized dual-base LSAG batch verifications confirmed")
