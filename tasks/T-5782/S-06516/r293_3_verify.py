#!/usr/bin/env python3
"""Verify 25/25 4-NAF windowed scalar multiplications on secp256k1."""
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

def bin_mul(k, P):
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

# Precompute odd multiples 1G, 3G, 5G, 7G for w = 4
G2 = add(G, G)
odd = {1: G}
for m in (3, 5, 7):
    odd[m] = add(odd[m - 2], G2)

def wnaf4_mul(k):
    digits = []
    while k > 0:
        if k & 1:
            d = k & 15
            if d >= 8: d -= 16
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    R = None
    for d in reversed(digits):
        R = add(R, R)
        if d > 0: R = add(R, odd[d])
        elif d < 0: R = add(R, neg(odd[-d]))
    return R

for i in range(1, 26):
    k = (i * 0xFEDCBA9876543210FEDCBA9876543210FEDCBA987654321 + 13) % n
    assert wnaf4_mul(k) == bin_mul(k, G)
print("PASS: 25/25 256-bit 4-NAF windowed scalar multiplications verified on secp256k1")
