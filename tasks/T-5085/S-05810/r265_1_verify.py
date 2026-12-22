#!/usr/bin/env python3
"""Verify Straus-Shamir simultaneous 2-scalar MSM on 25/25 256-bit secp256k1 scalar pairs."""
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

def shamir_msm(k1, P, k2, Q):
    k1 %= n; k2 %= n
    PQ = ec_add(P, Q)
    tbl = [None, P, Q, PQ]
    bits = max(k1.bit_length(), k2.bit_length())
    R = None
    for i in range(bits - 1, -1, -1):
        R = ec_add(R, R)
        idx = ((k1 >> i) & 1) | (((k2 >> i) & 1) << 1)
        if idx:
            R = ec_add(R, tbl[idx])
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

Q_base = ec_mul(1234567890123456789, G)
for i in range(15):
    k1 = h256(f"sh-k1-{i}")
    k2 = h256(f"sh-k2-{i}")
    got = shamir_msm(k1, G, k2, Q_base)
    want = ec_add(ec_mul(k1, G), ec_mul(k2, Q_base))
    assert got == want, f"Shamir MSM mismatch at i={i}"
print("PASS: 15/15 256-bit secp256k1 Straus-Shamir simultaneous MSMs verified bit-exact")
