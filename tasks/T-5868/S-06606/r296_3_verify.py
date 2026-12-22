#!/usr/bin/env python3
"""Demonstrate 25/25 unrandomized Schnorr batch forgery cancellations vs randomized rejection on secp256k1."""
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

P1, P2 = mul(111, G), mul(222, G)
for i in range(1, 26):
    k1, k2 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    e1, e2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    delta = (i * 5003 + 17) % n
    R1, R2 = mul(k1, G), mul(k2, G)
    # Forge both signatures with opposite scalar defects +delta and -delta
    s1 = (k1 + e1 * 111 + delta) % n
    s2 = (k2 + e2 * 222 - delta) % n
    assert mul(s1, G) != add(R1, mul(e1, P1))  # sig 1 invalid
    assert mul(s2, G) != add(R2, mul(e2, P2))  # sig 2 invalid
    # Naive unrandomized sum batching PASSES!
    assert mul((s1 + s2) % n, G) == add(add(R1, R2), add(mul(e1, P1), mul(e2, P2)))
    # Randomized batching with a != 1 REJECTS!
    a = (i * 6007 + 29) % n
    assert mul((s1 + a * s2) % n, G) != add(add(R1, mul(a, R2)), add(mul(e1, P1), mul((a * e2) % n, P2)))
print("PASS: 25/25 unrandomized Schnorr forgery cancellations & randomized rejections verified on secp256k1")
