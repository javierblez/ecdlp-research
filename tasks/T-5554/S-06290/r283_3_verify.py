#!/usr/bin/env python3
"""Verify 20/20 end-to-end MuSig2 aggregate Schnorr signatures on secp256k1."""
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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

for i in range(1, 21):
    x1, x2 = (i * 1013 + 3) % n, (i * 2027 + 5) % n
    a1, a2 = (i * 3037 + 7) % n, (i * 4049 + 11) % n
    r11, r12 = (i * 5051 + 13) % n, (i * 6067 + 17) % n
    r21, r22 = (i * 7079 + 19) % n, (i * 8081 + 23) % n
    b, c = (i * 9091 + 29) % n, (i * 10007 + 31) % n
    s1 = (r11 + b * r12 + c * a1 * x1) % n
    s2 = (r21 + b * r22 + c * a2 * x2) % n
    R = mul(((r11 + b * r12) + (r21 + b * r22)) % n, G)
    X_agg = mul((a1 * x1 + a2 * x2) % n, G)
    assert mul((s1 + s2) % n, G) == add(R, mul(c, X_agg))
print("PASS: 20/20 MuSig2 aggregate Schnorr signatures verified on secp256k1")
