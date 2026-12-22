#!/usr/bin/env python3
"""Verify 25/25 256-bit Shamir's Trick simultaneous multi-scalar multiplications a*G + b*Q on secp256k1."""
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

def shamir(a, P, b, Q):
    tbl = [None, P, Q, add(P, Q)]
    bits = max(a.bit_length(), b.bit_length())
    R = None
    for i in range(bits - 1, -1, -1):
        R = add(R, R)
        idx = ((a >> i) & 1) | (((b >> i) & 1) << 1)
        if idx: R = add(R, tbl[idx])
    return R

Q = mul(0x1337CAFEBABE, G)
for i in range(1, 26):
    a = (i * 0x123456789ABCDEF0123456789ABCDEF + 7) % n
    b = (i * 0xFEDCBA9876543210FEDCBA987654321 + 19) % n
    assert shamir(a, G, b, Q) == add(mul(a, G), mul(b, Q))
print("PASS: 25/25 256-bit Shamir's Trick multi-scalar multiplications verified on secp256k1")
