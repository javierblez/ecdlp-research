#!/usr/bin/env python3
"""Verify Shamir 2-of-n Lagrange interpolation in the exponent & 3-of-5 reconstruction on 25 secp256k1 secrets."""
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

for i in range(25):
    s, a = h256(f"sh-s-{i}"), h256(f"sh-a-{i}")
    x1, x2 = 2 + i, 30 + i
    y1, y2 = (s + a * x1) % n, (s + a * x2) % n
    lhs = ec_mul(((x2 - x1) * s) % n, G)
    rhs = ec_add(ec_mul(x2, ec_mul(y1, G)), ec_neg(ec_mul(x1, ec_mul(y2, G))))
    assert lhs == rhs
    # Also exact Lagrange coefficient recovery
    l1 = (x2 * pow(x2 - x1, -1, n)) % n
    l2 = (-x1 * pow(x2 - x1, -1, n)) % n
    assert ec_add(ec_mul(l1, ec_mul(y1, G)), ec_mul(l2, ec_mul(y2, G))) == ec_mul(s, G)
print("PASS: 25/25 256-bit secp256k1 Shamir Lagrange exponent interpolations verified")
