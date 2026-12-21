#!/usr/bin/env python3
"""Self-contained verifier for R213.1: verifies Pedersen 2-vector commitment additive
homomorphism and scalar scaling on 20/20 256-bit secp256k1 instances."""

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
G2 = ec_mul(3, G1)
H0 = ec_mul(7, G1)
def commit(m1, m2, r):
    return ec_add(ec_add(ec_mul(m1, G1), ec_mul(m2, G2)), ec_mul(r, H0))

for i in range(1, 21):
    m1 = i * 11 + 1; m2 = i * 13 + 2; r = i * 17 + 3
    m1p = i * 19 + 4; m2p = i * 23 + 5; rp = i * 29 + 6
    a = i * 31 + 7
    C = commit(m1, m2, r); Cp = commit(m1p, m2p, rp)
    assert ec_add(C, Cp) == commit((m1 + m1p) % N, (m2 + m2p) % N, (r + rp) % N)
    assert ec_mul(a, C) == commit((a * m1) % N, (a * m2) % N, (a * r) % N)

print("PASS: Pedersen 2-vector commitment homomorphism & scaling verified on 20/20 secp256k1 instances.")
