#!/usr/bin/env python3
"""Self-contained verifier for R211.2: verifies Okamoto representation collision
extracts d = log_{G1}(G2) on 20/20 secp256k1 collisions."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G1 = (GX, GY)
for i in range(1, 21):
    d = (i * 0x123456789ABCDEF + 7) % N
    G2 = ec_mul(d, G1)
    x1 = (i * 0x1111 + 3) % N; x2 = (i * 0x2222 + 5) % N
    delta = (i * 0x3333 + 11) % N
    x2p = (x2 + delta) % N
    x1p = (x1 - delta * d) % N
    assert ec_add(ec_mul(x1, G1), ec_mul(x2, G2)) == ec_add(ec_mul(x1p, G1), ec_mul(x2p, G2))
    d_rec = ((x1 - x1p) * pow((x2p - x2) % N, -1, N)) % N
    assert d_rec == d

print("PASS: Okamoto representation collision extracts d = log_{G1}(G2) on 20/20 secp256k1 instances.")
