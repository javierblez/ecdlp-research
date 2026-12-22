#!/usr/bin/env python3
"""Verify 25/25 128-bit GLV-Shamir scalar multiplications on secp256k1 using the actual CM endomorphism phi(x, y) = (beta*x, y)."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
beta = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
lam = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
a1 = 0x3086d221a7d46bcde86c90e49284eb15
b1 = -0xe4437ed6010e88286f547fa90abfe4c3
a2 = 0x114ca50f7a8e2f3f657c1108d9d44cfd8
b2 = 0x3086d221a7d46bcde86c90e49284eb15
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)

def neg(P): return None if P is None else (P[0], (-P[1]) % p)

def mul(k, P):
    if k < 0: k, P = -k, neg(P)
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

def glv_mul(k, P):
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    P1 = P if k1 >= 0 else neg(P)
    PhiP = ((beta * P[0]) % p, P[1])
    P2 = PhiP if k2 >= 0 else neg(PhiP)
    k1, k2 = abs(k1), abs(k2)
    assert k1.bit_length() <= 128 and k2.bit_length() <= 128
    tbl = [None, P1, P2, add(P1, P2)]
    bits = max(k1.bit_length(), k2.bit_length())
    R = None
    for i in range(bits - 1, -1, -1):
        R = add(R, R)
        idx = ((k1 >> i) & 1) | (((k2 >> i) & 1) << 1)
        if idx: R = add(R, tbl[idx])
    return R

for i in range(1, 26):
    k = (i * 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF + 19) % n
    assert glv_mul(k, G) == mul(k, G)
print("PASS: 25/25 128-bit GLV-Shamir scalar multiplications (using beta*x endomorphism) verified on secp256k1")
