#!/usr/bin/env python3
"""Verify 25/25 Okamoto identification proofs on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G1 = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

G2 = mul(0x2718281828459045 % n, G1)
for i in range(1, 26):
    x1, x2 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    r1, r2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    c = (i * 5003 + 17) % n
    Y = add(mul(x1, G1), mul(x2, G2))
    R = add(mul(r1, G1), mul(r2, G2))
    s1, s2 = (r1 + c * x1) % n, (r2 + c * x2) % n
    assert add(mul(s1, G1), mul(s2, G2)) == add(R, mul(c, Y))
print("PASS: 25/25 Okamoto identification proofs verified on secp256k1")
