#!/usr/bin/env python3
"""Self-contained verifier for R215.1: verifies Shamir 2-of-5 Lagrange interpolation
and Feldman VSS share verification on 20/20 256-bit secp256k1 instances."""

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
    a0 = (i * 0x111122223333 + 7) % N
    a1 = (i * 0x444455556666 + 13) % N
    C0 = ec_mul(a0, G); C1 = ec_mul(a1, G)
    x1, x2 = 2, 5
    s1 = (a0 + a1 * x1) % N; s2 = (a0 + a1 * x2) % N
    assert ec_mul(s1, G) == ec_add(C0, ec_mul(x1, C1))
    assert ec_mul(s2, G) == ec_add(C0, ec_mul(x2, C1))
    rec = ((x2 * s1 - x1 * s2) * pow((x2 - x1) % N, -1, N)) % N
    assert rec == a0

print("PASS: Shamir 2-of-5 Lagrange interpolation & Feldman VSS verified on 20/20 secp256k1 instances.")
