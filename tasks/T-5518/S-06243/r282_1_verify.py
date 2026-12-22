#!/usr/bin/env python3
"""Verify 20/20 FROST 2-of-3 Lagrange public-key reconstructions on secp256k1."""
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

for i in range(1, 21):
    s = (i * 0x1234567 + 13) % n
    a1 = (i * 0x7654321 + 29) % n
    s1 = (s + a1 * 1) % n
    s2 = (s + a1 * 3) % n
    # Lagrange coefficients for x in {1, 3} at x = 0: l1 = 3/(3-1) = 3/2, l2 = -1/2
    l1 = (3 * pow(2, -1, n)) % n
    l2 = (-1 * pow(2, -1, n)) % n
    assert (l1 * s1 + l2 * s2) % n == s
    assert add(mul(l1, mul(s1, G)), mul(l2, mul(s2, G))) == mul(s, G)
print("PASS: 20/20 FROST Lagrange key share reconstructions verified on secp256k1")
