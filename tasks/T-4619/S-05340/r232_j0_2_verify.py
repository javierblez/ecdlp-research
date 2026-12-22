#!/usr/bin/env python3
"""Self-contained verifier for Semaev 3rd summation polynomial f3 S3-symmetry, vanishing on P+Q+R=O, and j=0 CM equivariance on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
G = (GX, GY)
B = 7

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

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * x1 * x2 + 2 * B) * x3 + (x1 * x2)**2 - 4 * B * (x1 + x2)) % P

rng = random.Random(232101)
for i in range(20):
    k1 = rng.randrange(1, N)
    k2 = rng.randrange(1, N)
    k3 = (-k1 - k2) % N
    x1 = ec_mul(k1, G)[0]
    x2 = ec_mul(k2, G)[0]
    x3 = ec_mul(k3, G)[0]
    # 1. Exact vanishing on P + Q + R = O
    assert f3(x1, x2, x3) == 0
    # 2. Full S3 symmetry & CM equivariance on random triples
    r1, r2, r3 = rng.randrange(1, P), rng.randrange(1, P), rng.randrange(1, P)
    v = f3(r1, r2, r3)
    assert f3(r2, r1, r3) == v and f3(r2, r3, r1) == v
    assert f3((BETA * r1) % P, (BETA * r2) % P, (BETA * r3) % P) == (BETA * v) % P

print("PASS: Semaev f3 vanishing on 20/20 secp256k1 P+Q+R=O triples, S3 symmetry, and CM equivariance f3(bx)=b*f3(x) verified.")
