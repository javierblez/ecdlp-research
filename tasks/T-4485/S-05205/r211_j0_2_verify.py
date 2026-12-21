#!/usr/bin/env python3
"""Self-contained verifier for R211_j0: verifies real 256-bit secp256k1 GLV 2D
endomorphism decomposition k*G = k1*G + k2*phi(G) with |k1|, |k2| < 2^128 on 20/20 scalars."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
# Standard secp256k1 GLV short lattice basis (v1, v2)
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15
assert (A1 + B1 * LAM) % N == 0 and (A2 + B2 * LAM) % N == 0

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
    if k < 0:
        k = -k
        pt = (pt[0], (-pt[1]) % P)
    res = None; cur = pt
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

def phi(pt): return None if pt is None else ((BETA * pt[0]) % P, pt[1])

G = (GX, GY)
assert phi(G) == ec_mul(LAM, G)

for i in range(1, 21):
    k = (i * 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF + 19) % N
    c1 = (B2 * k + N // 2) // N
    c2 = (-B1 * k + N // 2) // N
    k1 = k - c1 * A1 - c2 * A2
    k2 = -c1 * B1 - c2 * B2
    assert abs(k1) < (1 << 128) and abs(k2) < (1 << 128)
    assert (k1 + k2 * LAM - k) % N == 0
    assert ec_add(ec_mul(k1, G), ec_mul(k2, phi(G))) == ec_mul(k, G)

print("PASS: Real 256-bit secp256k1 GLV decomposition (|k1|,|k2| < 2^128) verified on 20/20 scalars.")
