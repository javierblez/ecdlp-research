#!/usr/bin/env python3
"""Verify 25/25 parallel Blind Schnorr ROS linear-combination homomorphisms on secp256k1."""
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

x = 0xCAFEBABE1234567 % n
Y = mul(x, G)
for i in range(1, 26):
    k1, k2 = (i * 1301 + 3) % n, (i * 1907 + 7) % n
    c1, c2 = (i * 2707 + 11) % n, (i * 3109 + 19) % n
    w = (i * 4099 + 23) % n
    R1, R2 = mul(k1, G), mul(k2, G)
    s1, s2 = (k1 + c1 * x) % n, (k2 + c2 * x) % n
    assert mul((s1 + w * s2) % n, G) == add(add(R1, mul(w, R2)), mul((c1 + w * c2) % n, Y))
print("PASS: 25/25 parallel Blind Schnorr ROS combinations verified on secp256k1")
