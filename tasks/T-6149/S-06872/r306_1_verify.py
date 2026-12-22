#!/usr/bin/env python3
"""Verify 25/25 2-of-t Shamir Lagrange group-exponent reconstructions on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def neg(P): return None if P is None else (P[0], (-P[1]) % p)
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

for i in range(1, 26):
    a0, a1 = (i * 10009 + 7) % n, (i * 20021 + 13) % n
    x1, x2 = i, i + 17
    S1 = mul((a0 + a1 * x1) % n, G)
    S2 = mul((a0 + a1 * x2) % n, G)
    lhs = mul(((x2 - x1) * a0) % n, G)
    rhs = add(mul(x2, S1), neg(mul(x1, S2)))
    assert lhs == rhs
print("PASS: 25/25 Shamir 2-of-t Lagrange group reconstructions verified on secp256k1")
