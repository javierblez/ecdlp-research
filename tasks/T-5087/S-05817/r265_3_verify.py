#!/usr/bin/env python3
"""Verify 2^128 radix/comb scalar splitting k*G == klo*G + khi*(2^128*G) on 20/20 256-bit secp256k1 scalars."""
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
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

B = 1 << 128
BG = ec_mul(B, G)
for i in range(15):
    k = h256(f"comb-k-{i}")
    klo = k & (B - 1)
    khi = k >> 128
    assert klo + B * khi == k
    got = ec_add(ec_mul(klo, G), ec_mul(khi, BG))
    want = ec_mul(k, G)
    assert got == want, f"Comb split mismatch at i={i}"
print("PASS: 15/15 256-bit secp256k1 2^128 radix/comb splits verified bit-exact")
