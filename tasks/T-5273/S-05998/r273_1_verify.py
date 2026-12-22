#!/usr/bin/env python3
"""Verify 20/20 256-bit secp256k1 Bulletproofs IPA 2-to-1 vector-commitment foldings with u*v = 1 (mod n)."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G1 = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

G2 = ec_mul(h256("ipa-G2"), G1)
for i in range(20):
    a1, a2 = h256(f"ip-a1-{i}"), h256(f"ip-a2-{i}")
    u = h256(f"ip-u-{i}")
    v = pow(u, -1, n)
    P_com = ec_add(ec_mul(a1, G1), ec_mul(a2, G2))
    L = ec_mul(a1, G2)
    R = ec_mul(a2, G1)
    ap = (u * a1 + v * a2) % n
    Gp = ec_add(ec_mul(v, G1), ec_mul(u, G2))
    lhs = ec_mul(ap, Gp)
    rhs = ec_add(ec_add(P_com, ec_mul((u * u) % n, L)), ec_mul((v * v) % n, R))
    assert lhs == rhs
print("PASS: 20/20 256-bit secp256k1 Bulletproofs IPA 2-to-1 vector-commitment foldings verified")
