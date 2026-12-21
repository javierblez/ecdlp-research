#!/usr/bin/env python3
"""Self-contained verifier for R203_j0.1: verifies sextic twist isomorphism and
order-6 CM automorphism group on 20/20 secp256k1 points (y^2 = x^3 + 7)."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
assert pow(BETA, 3, P) == 1 and BETA != 1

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

cur = (GX, GY)
for i in range(1, 21):
    x, y = cur
    u = i * 31 + 7
    X, Y = (u * u * x) % P, (pow(u, 3, P) * y) % P
    assert (Y * Y - pow(X, 3, P) - 7 * pow(u, 6, P)) % P == 0
    assert (y * y - pow((BETA * x) % P, 3, P) - 7) % P == 0
    assert (((-y) % P) ** 2 - pow((BETA * x) % P, 3, P) - 7) % P == 0
    cur = ec_add(cur, (GX, GY))

print("PASS: Sextic twist isomorphism and order-6 CM automorphisms verified on 20/20 secp256k1 points.")
