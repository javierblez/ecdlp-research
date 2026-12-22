#!/usr/bin/env python3
"""Verify 25/25 Chaum-Pedersen 2-transcript special soundness witness extractions on secp256k1."""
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
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

H = mul(0x1337, G)
for i in range(1, 26):
    x = (i * 3023 + 11) % n
    k = (i * 4001 + 13) % n
    c1, c2 = (i * 5003 + 17) % n, (i * 6007 + 23) % n
    s1, s2 = (k + c1 * x) % n, (k + c2 * x) % n
    x_rec = ((s1 - s2) * pow((c1 - c2) % n, -1, n)) % n
    assert x_rec == x
    Y, Z = mul(x, G), mul(x, H)
    assert mul((s1 - s2) % n, G) == mul((c1 - c2) % n, Y)
    assert mul((s1 - s2) % n, H) == mul((c1 - c2) % n, Z)
print("PASS: 25/25 Chaum-Pedersen special soundness witness extractions verified on secp256k1")
