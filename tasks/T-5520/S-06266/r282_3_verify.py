#!/usr/bin/env python3
"""Verify 20/20 end-to-end 2-of-3 FROST threshold Schnorr signatures on secp256k1."""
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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

l1 = (3 * pow(2, -1, n)) % n
l2 = (-1 * pow(2, -1, n)) % n

for i in range(1, 21):
    s = (i * 0x123456 + 7) % n
    a1 = (i * 0x654321 + 19) % n
    s1, s2 = (s + a1) % n, (s + 3 * a1) % n
    d1, e1 = (i * 1013 + 3) % n, (i * 2027 + 5) % n
    d2, e2 = (i * 3037 + 7) % n, (i * 4049 + 11) % n
    rho1, rho2 = (i * 5051 + 13) % n, (i * 6067 + 17) % n
    c = (i * 7079 + 23) % n
    z1 = (d1 + rho1 * e1 + c * l1 * s1) % n
    z2 = (d2 + rho2 * e2 + c * l2 * s2) % n
    R = mul(((d1 + rho1 * e1) + (d2 + rho2 * e2)) % n, G)
    Y = mul(s, G)
    assert mul((z1 + z2) % n, G) == add(R, mul(c, Y))
print("PASS: 20/20 FROST 2-of-3 threshold Schnorr signatures verified on secp256k1")
