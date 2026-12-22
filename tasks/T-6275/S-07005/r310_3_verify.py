#!/usr/bin/env python3
"""Verify 25/25 Pedersen commitment binding-to-ECDLP discrete-log recoveries on secp256k1."""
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

h_dlog = 0xCAFEBABE987654321 % n
H = mul(h_dlog, G)
for i in range(1, 26):
    v1, r1 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    dr = (i * 3023 + 11) % n
    r2 = (r1 + dr) % n
    v2 = (v1 - dr * h_dlog) % n
    assert add(mul(v1, G), mul(r1, H)) == add(mul(v2, G), mul(r2, H))
    assert mul((v1 - v2) % n, G) == mul((r2 - r1) % n, H)
    rec = ((v1 - v2) * pow(r2 - r1, -1, n)) % n
    assert rec == h_dlog
print("PASS: 25/25 Pedersen binding-to-ECDLP discrete-log recoveries verified on secp256k1")
