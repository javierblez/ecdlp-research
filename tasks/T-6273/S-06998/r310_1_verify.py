#!/usr/bin/env python3
"""Verify 25/25 Pedersen commitment additive & scalar homomorphisms on secp256k1."""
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

H = mul(0x50929B74C1A04954B78B4B6035E97A5E % n, G)
for i in range(1, 26):
    v1, r1 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    v2, r2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    u = (i * 5003 + 17) % n
    C1 = add(mul(v1, G), mul(r1, H))
    C2 = add(mul(v2, G), mul(r2, H))
    assert add(C1, C2) == add(mul((v1 + v2) % n, G), mul((r1 + r2) % n, H))
    assert mul(u, C1) == add(mul((u * v1) % n, G), mul((u * r1) % n, H))
print("PASS: 25/25 Pedersen commitment homomorphisms verified on secp256k1")
