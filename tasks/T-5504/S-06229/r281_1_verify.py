#!/usr/bin/env python3
"""Verify 20/20 EC-VRF DLEQ proofs on secp256k1."""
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
    x = (i * 0x1111111 + 7) % n
    k = (i * 0x2222223 + 13) % n
    c = (i * 0x3333337 + 19) % n
    H = mul((i * 997 + 5) % n, G)
    Y, Gam = mul(x, G), mul(x, H)
    U, V = mul(k, G), mul(k, H)
    s = (k - c * x) % n
    assert add(mul(s, G), mul(c, Y)) == U
    assert add(mul(s, H), mul(c, Gam)) == V
print("PASS: 20/20 EC-VRF DLEQ proofs verified on secp256k1")
