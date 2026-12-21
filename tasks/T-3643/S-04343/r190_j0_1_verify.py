#!/usr/bin/env python3
"""Self-contained verifier for R190_j0.1: verifies Shamir's trick simultaneous
multi-scalar multiplication k1*G + k2*phi(G) == (k1 + k2*lam)*G on 20/20 secp256k1 pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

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

def shamir_msm(k1, P1, k2, P2):
    P12 = ec_add(P1, P2)
    bits = max(k1.bit_length(), k2.bit_length())
    acc = None
    for b in range(bits - 1, -1, -1):
        acc = ec_add(acc, acc)
        b1 = (k1 >> b) & 1
        b2 = (k2 >> b) & 1
        if b1 and b2: acc = ec_add(acc, P12)
        elif b1: acc = ec_add(acc, P1)
        elif b2: acc = ec_add(acc, P2)
    return acc

G = (GX, GY)
phiG = ((BETA * GX) % P, GY)
for i in range(1, 21):
    k1 = (i * 0x123456789ABCDEF + 7) % (1 << 64)
    k2 = (i * 0xFEDCBA987654321 + 13) % (1 << 64)
    assert shamir_msm(k1, G, k2, phiG) == ec_mul((k1 + k2 * LAM) % N, G)

print("PASS: Shamir simultaneous MSM k1*G + k2*phi(G) == (k1+k2*lam)*G verified on 20/20 secp256k1 pairs.")
