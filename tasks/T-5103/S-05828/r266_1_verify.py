#!/usr/bin/env python3
"""Verify Pedersen commitment binding reduction to ECDLP: extract 25/25 256-bit dlog_G(H) on secp256k1."""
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
    s = h256(f"ped-s-{i}")
    H = ec_mul(s, G)
    m1, r1 = h256(f"ped-m1-{i}"), h256(f"ped-r1-{i}")
    m2 = h256(f"ped-m2-{i}")
    # Construct colliding opening (m2, r2) via trapdoor s
    r2 = (r1 + (m1 - m2) * pow(s, -1, n)) % n
    C1 = ec_add(ec_mul(m1, G), ec_mul(r1, H))
    C2 = ec_add(ec_mul(m2, G), ec_mul(r2, H))
    assert C1 == C2
    # Extract dlog_G(H) from collision
    s_ext = ((m1 - m2) * pow(r2 - r1, -1, n)) % n
    assert s_ext == s, f"Pedersen dlog extraction failed at i={i}"
print("PASS: 25/25 256-bit secp256k1 Pedersen collision -> dlog_G(H) extractions verified")
