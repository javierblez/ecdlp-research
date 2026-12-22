#!/usr/bin/env python3
"""Verify randomized batch verification of EC-VRF DLEQ proofs on secp256k1."""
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
    x = (i * 0x1010101 + 7) % n
    k1, k2 = (i * 0x2020203 + 13) % n, (i * 0x3030307 + 19) % n
    c1, c2 = (i * 503 + 11) % n, (i * 607 + 23) % n
    a = (i * 809 + 31) % n
    H = mul((i * 1013 + 7) % n, G)
    Y, Gam = mul(x, G), mul(x, H)
    U1, U2 = mul(k1, G), mul(k2, G)
    V1, V2 = mul(k1, H), mul(k2, H)
    s1, s2 = (k1 - c1 * x) % n, (k2 - c2 * x) % n
    assert add(mul((s1 + a * s2) % n, G), mul((c1 + a * c2) % n, Y)) == add(U1, mul(a, U2))
    assert add(mul((s1 + a * s2) % n, H), mul((c1 + a * c2) % n, Gam)) == add(V1, mul(a, V2))
print("PASS: 20/20 randomized EC-VRF DLEQ batches verified on secp256k1")
