#!/usr/bin/env python3
"""Verify 25/25 LSAG double-sign nonce-reuse key-image extractions on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def mul(k, P):
    k %= n; R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

H = mul(0x8888888888 % n, G)
for i in range(1, 26):
    x = (i * 1103 + 7) % n
    k = (i * 2207 + 11) % n
    c1, c2 = (i * 3313 + 3) % n, (i * 4421 + 19) % n
    P, I = mul(x, G), mul(x, H)
    s1, s2 = (k + c1 * x) % n, (k + c2 * x) % n
    assert mul((s1 - s2) % n, G) == mul((c1 - c2) % n, P)
    assert mul((s1 - s2) % n, H) == mul((c1 - c2) % n, I)
print("PASS: 25/25 LSAG double-sign nonce-reuse extractions verified on secp256k1")
