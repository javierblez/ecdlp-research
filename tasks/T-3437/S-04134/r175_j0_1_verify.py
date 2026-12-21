#!/usr/bin/env python3
"""Self-contained verifier for R175_j0.1: CM endomorphism phi^3(P)=P and
phi^2(P) + phi(P) + P = O on secp256k1 (y^2 = x^3 + 7, j = 0)."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

assert (BETA * BETA + BETA + 1) % P == 0
assert (LAM * LAM + LAM + 1) % N == 0

def ec_add(A, B):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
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

def phi(pt):
    if pt is None: return None
    return ((BETA * pt[0]) % P, pt[1])

G = (GX, GY)
for i in range(1, 21):
    Q = ec_mul(i * 0x123456789ABCDEF + 7, G)
    pQ = phi(Q)
    p2Q = phi(pQ)
    p3Q = phi(p2Q)
    assert pQ == ec_mul(LAM, Q), f"phi(Q) != lam*Q at {i}"
    assert p3Q == Q, f"phi^3(Q) != Q at {i}"
    assert ec_add(ec_add(p2Q, pQ), Q) is None, f"phi^2+phi+1 != O at {i}"

print("PASS: j=0 CM endomorphism phi^2+phi+1=0 and phi^3=id verified on 20/20 secp256k1 points.")
