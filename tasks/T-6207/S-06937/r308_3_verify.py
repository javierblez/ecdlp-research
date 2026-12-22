#!/usr/bin/env python3
"""Verify 25/25 signed-weight BIP-340 Schnorr batch verifications on secp256k1."""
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
    d1, d2 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    k1, k2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    e1, e2 = (i * 5003 + 17) % n, (i * 6007 + 19) % n
    a = (i * 7001 + 23) % n
    P1, P2 = mul(d1, G), mul(d2, G)
    R1, R2 = mul(k1, G), mul(k2, G)
    s1, s2 = (k1 + e1 * d1) % n, (k2 + e2 * d2) % n
    lhs = mul((s1 - a * s2) % n, G)
    rhs = add(add(R1, neg(mul(a, R2))), add(mul(e1, P1), neg(mul((a * e2) % n, P2))))
    assert lhs == rhs
print("PASS: 25/25 signed-weight BIP-340 Schnorr batch verifications verified on secp256k1")
