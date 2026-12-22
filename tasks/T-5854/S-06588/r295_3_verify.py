#!/usr/bin/env python3
"""Verify 25/25 3-scalar Straus/Shamir simultaneous multi-scalar multiplications a*P + b*Q + c*R on secp256k1."""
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
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

P1, P2, P3 = G, mul(0x1337, G), mul(0xBEEF, G)
tbl = [None] * 8
for mask in range(1, 8):
    acc = None
    if mask & 1: acc = add(acc, P1)
    if mask & 2: acc = add(acc, P2)
    if mask & 4: acc = add(acc, P3)
    tbl[mask] = acc

for i in range(1, 26):
    a = (i * 0x1111111111111111 + 3) % n
    b = (i * 0x2222222222222223 + 7) % n
    c = (i * 0x3333333333333337 + 11) % n
    bits = max(a.bit_length(), b.bit_length(), c.bit_length())
    R = None
    for bit in range(bits - 1, -1, -1):
        R = add(R, R)
        mask = ((a >> bit) & 1) | (((b >> bit) & 1) << 1) | (((c >> bit) & 1) << 2)
        if mask: R = add(R, tbl[mask])
    assert R == add(add(mul(a, P1), mul(b, P2)), mul(c, P3))
print("PASS: 25/25 3-scalar Straus/Shamir simultaneous multiplications verified on secp256k1")
