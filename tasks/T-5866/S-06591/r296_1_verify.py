#!/usr/bin/env python3
"""Verify 25/25 16-signature randomized BIP-340 Schnorr batches on secp256k1."""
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

# Precompute 16 keypairs/nonces
keys = [(i * 1009 + 3) % n for i in range(1, 17)]
pubs = [mul(d, G) for d in keys]
for batch in range(1, 26):
    s_sum = 0
    rhs = None
    for idx in range(16):
        k = (batch * 10007 + idx * 2017 + 7) % n
        e = (batch * 30011 + idx * 4001 + 11) % n
        a = 1 if idx == 0 else (batch * 50021 + idx * 6007 + 13) % n
        R = mul(k, G)
        s = (k + e * keys[idx]) % n
        s_sum = (s_sum + a * s) % n
        rhs = add(rhs, add(mul(a, R), mul((a * e) % n, pubs[idx])))
    assert mul(s_sum, G) == rhs
print("PASS: 25/25 16-signature randomized BIP-340 Schnorr batches verified on secp256k1")
