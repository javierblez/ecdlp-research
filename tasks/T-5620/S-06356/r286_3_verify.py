#!/usr/bin/env python3
"""Verify 20/20 Pedersen commitment binding ECDLP extractions on secp256k1."""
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
    h_secret = (i * 0x123456 + 7) % n
    G2 = mul(h_secret, G)
    a1, a2 = (i * 1013 + 3) % n, (i * 2027 + 5) % n
    delta = (i * 3037 + 11) % n
    a2p = (a2 + delta) % n
    a1p = (a1 - delta * h_secret) % n
    assert add(mul(a1, G), mul(a2, G2)) == add(mul(a1p, G), mul(a2p, G2))
    assert mul((a1 - a1p) % n, G) == mul((a2p - a2) % n, G2)
    h_rec = ((a1 - a1p) * pow((a2p - a2) % n, -1, n)) % n
    assert h_rec == h_secret
print("PASS: 20/20 Pedersen commitment binding ECDLP extractions verified on secp256k1")
