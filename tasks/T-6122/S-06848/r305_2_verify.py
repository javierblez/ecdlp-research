#!/usr/bin/env python3
"""Verify 25/25 randomized 2-signature EdDSA batch verifications on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

for i in range(1, 26):
    a1, a2 = (i * 1013 + 3) % n, (i * 2027 + 5) % n
    r1, r2 = (i * 3037 + 7) % n, (i * 4049 + 11) % n
    h1, h2 = (i * 5051 + 13) % n, (i * 6067 + 17) % n
    z1, z2 = (i * 7079 + 19) % n, (i * 8087 + 23) % n
    A1, A2 = mul(a1, B), mul(a2, B)
    R1, R2 = mul(r1, B), mul(r2, B)
    S1, S2 = (r1 + h1 * a1) % n, (r2 + h2 * a2) % n
    lhs = mul((z1 * S1 + z2 * S2) % n, B)
    rhs = add(add(mul(z1, R1), mul(z2, R2)), add(mul((z1 * h1) % n, A1), mul((z2 * h2) % n, A2)))
    assert lhs == rhs
print("PASS: 25/25 randomized 2-signature EdDSA batches verified")
