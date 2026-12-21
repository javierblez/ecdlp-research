#!/usr/bin/env python3
"""Self-contained verifier for R176_j0.1: Semaev f3 CM equivariance
f3(beta*x1, beta*x2, beta*x3) == beta * f3(x1, x2, x3) (mod P) and vanishing
f3(x(P), x(Q), x(P+Q)) == 0 on 20 secp256k1 point pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def f3(x1, x2, x3):
    t1 = pow(x1 - x2, 2, P) * pow(x3, 2, P)
    t2 = 2 * ((x1 + x2) * (x1 * x2) + 2 * B) * x3
    t3 = pow(x1 * x2, 2, P) - 4 * B * (x1 + x2)
    return (t1 - t2 + t3) % P

def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res

G = (GX, GY)
for i in range(1, 21):
    # General non-vanishing equivariance test
    x1 = (i * 0x11111111111111 + 3) % P
    x2 = (i * 0x22222222222222 + 19) % P
    x3 = (i * 0x33333333333333 + 71) % P
    assert f3(BETA * x1 % P, BETA * x2 % P, BETA * x3 % P) == (BETA * f3(x1, x2, x3)) % P
    # Curve vanishing test: f3(x(P), x(Q), x(P+Q)) == 0
    P1 = ec_mul(i * 17 + 5, G)
    P2 = ec_mul(i * 31 + 11, G)
    P3 = ec_add(P1, P2)
    assert f3(P1[0], P2[0], P3[0]) == 0
    assert f3(BETA * P1[0] % P, BETA * P2[0] % P, BETA * P3[0] % P) == 0

print("PASS: Semaev f3 CM equivariance and curve vanishing verified on 20/20 secp256k1 instances.")
