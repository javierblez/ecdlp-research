#!/usr/bin/env python3
"""Verify EC-ElGamal additive ciphertext homomorphism on 20/20 256-bit secp256k1 ciphertext pairs."""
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

for i in range(20):
    d = h256(f"eh-d-{i}")
    Q = ec_mul(d, G)
    ka, kb = h256(f"eh-ka-{i}"), h256(f"eh-kb-{i}")
    Ma, Mb = ec_mul(h256(f"eh-ma-{i}"), G), ec_mul(h256(f"eh-mb-{i}"), G)
    C1a, C2a = ec_mul(ka, G), ec_add(Ma, ec_mul(ka, Q))
    C1b, C2b = ec_mul(kb, G), ec_add(Mb, ec_mul(kb, Q))
    C1s, C2s = ec_add(C1a, C1b), ec_add(C2a, C2b)
    assert ec_add(C2s, ec_neg(ec_mul(d, C1s))) == ec_add(Ma, Mb)
print("PASS: 20/20 256-bit secp256k1 EC-ElGamal homomorphic ciphertext additions verified")
