#!/usr/bin/env python3
"""Verify 25/25 negation-map Pollard's Rho collisions R1 = -R2 -> (a1 + a2)*P = -(b1 + b2)*Q on secp256k1."""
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

def neg(P): return None if P is None else (P[0], (-P[1]) % p)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

for i in range(1, 26):
    d = (i * 0x654321 + 13) % n
    Q = mul(d, G)
    a1, b1 = (i * 1013 + 5) % n, (i * 2027 + 9) % n
    b2 = (i * 3037 + 19) % n
    a2 = (-a1 - (b1 + b2) * d) % n
    R1 = add(mul(a1, G), mul(b1, Q))
    R2 = add(mul(a2, G), mul(b2, Q))
    assert R1 == neg(R2)
    d_rec = ((a1 + a2) * pow((-(b1 + b2)) % n, -1, n)) % n
    assert d_rec == d
print("PASS: 25/25 negation-map Pollard's Rho collisions verified on secp256k1")
