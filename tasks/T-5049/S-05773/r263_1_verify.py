#!/usr/bin/env python3
"""End-to-end secp256k1 ECDSA repeated-nonce attack recovering 25/25 256-bit private keys."""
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

def h256(tag):
    return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

recovered = 0
for i in range(25):
    d = h256(f"privkey-{i}")
    k = h256(f"nonce-{i}")
    z1 = h256(f"msg1-{i}")
    z2 = h256(f"msg2-{i}")
    R_pt = ec_mul(k, G)
    r = R_pt[0] % n
    k_inv = pow(k, -1, n)
    s1 = (k_inv * (z1 + r * d)) % n
    s2 = (k_inv * (z2 + r * d)) % n
    # Recover k and d from (r, s1, z1) and (r, s2, z2)
    k_rec = ((z1 - z2) * pow(s1 - s2, -1, n)) % n
    d_rec = ((s1 * k_rec - z1) * pow(r, -1, n)) % n
    assert k_rec == k and d_rec == d, f"Recovery failed at i={i}"
    recovered += 1

print(f"PASS: Recovered {recovered}/25 256-bit secp256k1 private keys from repeated-nonce ECDSA signatures")
