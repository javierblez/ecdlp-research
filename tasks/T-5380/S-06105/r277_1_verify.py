#!/usr/bin/env python3
"""Verify 25/25 256-bit secp256k1 blind Schnorr signature blinding/unblinding completions."""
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

for i in range(25):
    d, k = h256(f"bs-d-{i}"), h256(f"bs-k-{i}")
    a, b, cp = h256(f"bs-a-{i}"), h256(f"bs-b-{i}"), h256(f"bs-cp-{i}")
    Q, R = ec_mul(d, G), ec_mul(k, G)
    Rp = ec_add(ec_add(R, ec_mul(a, G)), ec_mul(b, Q))
    c = (cp + b) % n
    s = (k + c * d) % n
    sp = (s + a) % n
    assert ec_mul(sp, G) == ec_add(Rp, ec_mul(cp, Q))
print("PASS: 25/25 256-bit secp256k1 blind Schnorr signatures verified")
