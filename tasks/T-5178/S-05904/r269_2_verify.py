#!/usr/bin/env python3
"""Verify Feldman VSS quadratic share verification on 20/20 3-of-5 secp256k1 shares."""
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

checked = 0
for trial in range(4):
    s, a1, a2 = h256(f"vss-s-{trial}"), h256(f"vss-a1-{trial}"), h256(f"vss-a2-{trial}")
    C0, C1, C2 = ec_mul(s, G), ec_mul(a1, G), ec_mul(a2, G)
    for x in range(1, 6):
        y = (s + a1 * x + a2 * x * x) % n
        lhs = ec_mul(y, G)
        rhs = ec_add(ec_add(C0, ec_mul(x, C1)), ec_mul(x * x, C2))
        assert lhs == rhs
        checked += 1
print(f"PASS: {checked}/{checked} 3-of-5 256-bit secp256k1 Feldman VSS share verifications passed")
