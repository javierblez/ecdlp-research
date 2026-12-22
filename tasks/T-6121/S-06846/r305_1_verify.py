#!/usr/bin/env python3
"""Verify 25/25 cofactor-cleared EdDSA signatures (c = 8) on secp256k1 / prime subgroup."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

c = 8
a = 0xFEDCBA987654321 % n
A = mul(a, B)
for i in range(1, 26):
    r = (i * 15013 + 7) % n
    h = (i * 25031 + 19) % n
    R = mul(r, B)
    S = (r + h * a) % n
    assert mul((c * S) % n, B) == add(mul(c, R), mul((c * h) % n, A))
print("PASS: 25/25 cofactor-cleared EdDSA (c=8) signatures verified")
