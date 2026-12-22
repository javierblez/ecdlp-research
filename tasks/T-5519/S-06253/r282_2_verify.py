#!/usr/bin/env python3
"""Verify 20/20 FROST binding-factor commitment aggregations on secp256k1."""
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
    d1, e1 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    d2, e2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    rho1, rho2 = (i * 5003 + 17) % n, (i * 6007 + 19) % n
    R_agg = add(add(mul(d1, G), mul(rho1, mul(e1, G))), add(mul(d2, G), mul(rho2, mul(e2, G))))
    k_agg = ((d1 + rho1 * e1) + (d2 + rho2 * e2)) % n
    assert R_agg == mul(k_agg, G)
print("PASS: 20/20 FROST binding-factor commitment aggregations verified on secp256k1")
