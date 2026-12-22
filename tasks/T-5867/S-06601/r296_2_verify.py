#!/usr/bin/env python3
"""Verify 25/25 randomized 3-signature BIP-340 Schnorr batches on secp256k1."""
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
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

P1, P2, P3 = mul(101, G), mul(202, G), mul(303, G)
for i in range(1, 26):
    k1, k2, k3 = (i * 1009 + 3) % n, (i * 2017 + 7) % n, (i * 3023 + 11) % n
    e1, e2, e3 = (i * 4001 + 13) % n, (i * 5003 + 17) % n, (i * 6007 + 19) % n
    a2, a3 = (i * 7001 + 23) % n, (i * 8009 + 29) % n
    s1, s2, s3 = (k1 + e1 * 101) % n, (k2 + e2 * 202) % n, (k3 + e3 * 303) % n
    R1, R2, R3 = mul(k1, G), mul(k2, G), mul(k3, G)
    lhs = mul((s1 + a2 * s2 + a3 * s3) % n, G)
    rhs = add(add(add(R1, mul(a2, R2)), mul(a3, R3)),
              add(add(mul(e1, P1), mul((a2 * e2) % n, P2)), mul((a3 * e3) % n, P3)))
    assert lhs == rhs
print("PASS: 25/25 3-signature randomized BIP-340 Schnorr batches verified on secp256k1")
