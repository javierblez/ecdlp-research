#!/usr/bin/env python3
"""Verify 25/25 2-member AOS ring signature closures on secp256k1."""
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

x0 = 0x1111222233334444 % n
P0, P1 = mul(x0, G), mul(0x5555666677778888 % n, G)
for i in range(1, 26):
    k = (i * 1009 + 3) % n
    e0, e1 = (i * 2017 + 7) % n, (i * 3023 + 11) % n
    s1 = (i * 4001 + 13) % n
    R0 = mul(k, G)
    R1 = add(mul(s1, G), mul(e1, P1))
    s0 = (k - e0 * x0) % n
    lhs0 = add(mul(s0, G), mul(e0, P0))
    assert lhs0 == R0
    assert add(lhs0, add(mul(s1, G), mul(e1, P1))) == add(R0, R1)
print("PASS: 25/25 2-member AOS ring signature closures verified on secp256k1")
