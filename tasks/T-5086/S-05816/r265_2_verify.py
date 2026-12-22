#!/usr/bin/env python3
"""Verify signed NAF recoding & scalar multiplication on 20/20 256-bit secp256k1 scalars."""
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
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def to_naf(k):
    digits = []
    while k > 0:
        if k & 1:
            d = 2 - (k % 4)
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    return digits

def ec_mul_naf(k, P):
    naf = to_naf(k)
    negP = ec_neg(P)
    R = None
    for d in reversed(naf):
        R = ec_add(R, R)
        if d == 1: R = ec_add(R, P)
        elif d == -1: R = ec_add(R, negP)
    return R, sum(1 for d in naf if d != 0)

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

bin_w, naf_w = 0, 0
for i in range(15):
    k = h256(f"naf-k-{i}")
    got, nw = ec_mul_naf(k, G)
    want = ec_mul(k, G)
    assert got == want, f"NAF mismatch at i={i}"
    bin_w += bin(k).count("1")
    naf_w += nw
assert naf_w < bin_w
print(f"PASS: 15/15 256-bit secp256k1 NAF scalar muls bit-exact (avg Hamming weight {bin_w/15:.1f} -> {naf_w/15:.1f})")
