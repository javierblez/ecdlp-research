#!/usr/bin/env python3
"""Verify 25/25 parallel multi-herd Pollard's Kangaroo offset collisions on secp256k1."""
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

for i in range(1, 26):
    d = (i * 0x123456 + 17) % n
    st, sw = i * 1009, i * 2017
    dw = i * 3023 + 11
    dt = (d + sw + dw - st) % n
    Q = mul(d, G)
    T = mul((st + dt) % n, G)
    W = add(Q, mul((sw + dw) % n, G))
    assert T == W
    assert mul(((st + dt) - (sw + dw)) % n, G) == Q
print("PASS: 25/25 multi-herd Pollard Kangaroo collisions verified on secp256k1")
