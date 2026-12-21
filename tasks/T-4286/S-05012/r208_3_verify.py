#!/usr/bin/env python3
"""Self-contained verifier for R208.3: verifies two-transcript Schnorr forking
secret key extraction sk = (s1 - s2)*(c1 - c2)^(-1) mod n on 20/20 secp256k1 sessions."""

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

G = (GX, GY)
for i in range(1, 21):
    sk = (i * 0x123456789ABCDEF + 7) % N
    k = (i * 0xFEDCBA987654321 + 13) % N
    c1 = (i * 0x1111222233334444 + 3) % N
    c2 = (i * 0x5555666677778888 + 9) % N
    s1 = (k + c1 * sk) % N
    s2 = (k + c2 * sk) % N
    Y = ec_mul(sk, G); R = ec_mul(k, G)
    assert ec_mul(s1, G) == ec_add(R, ec_mul(c1, Y))
    assert ec_mul(s2, G) == ec_add(R, ec_mul(c2, Y))
    recovered = ((s1 - s2) * pow((c1 - c2) % N, -1, N)) % N
    assert recovered == sk

print("PASS: Two-transcript Schnorr forking secret extraction verified on 20/20 secp256k1 sessions.")
