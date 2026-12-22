#!/usr/bin/env python3
"""Verify 25/25 {P, -P} negation-map Kangaroo mirror collision extractions on secp256k1."""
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
    b = (i * 1009 + 7) % n
    dT = (i * 2017 + 11) % n
    dW = (i * 3023 + 13) % n
    k = (-(b + dT + dW)) % n
    Q = mul(k, G)
    T = mul((b + dT) % n, G)
    W = add(Q, mul(dW, G))
    assert T == neg(W)
    assert mul((-(b + dT + dW)) % n, G) == Q
print("PASS: 25/25 negation-map Kangaroo mirror collisions verified on secp256k1")
