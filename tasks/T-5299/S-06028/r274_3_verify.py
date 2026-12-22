#!/usr/bin/env python3
"""Verify 25/25 256-bit secp256k1 Maurer-Wolf Square-DH to CDH reductions."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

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

inv2 = pow(2, -1, n)
for i in range(25):
    a, b = h256(f"sq-a-{i}"), h256(f"sq-b-{i}")
    sq_ab = ec_mul(((a + b) ** 2) % n, G)
    sq_a = ec_mul((a * a) % n, G)
    sq_b = ec_mul((b * b) % n, G)
    two_abG = ec_add(ec_add(sq_ab, ec_neg(sq_a)), ec_neg(sq_b))
    assert two_abG == ec_mul((2 * a * b) % n, G)
    assert ec_mul(inv2, two_abG) == ec_mul((a * b) % n, G)
print("PASS: 25/25 256-bit secp256k1 Maurer-Wolf Square-DH to CDH reductions verified")
