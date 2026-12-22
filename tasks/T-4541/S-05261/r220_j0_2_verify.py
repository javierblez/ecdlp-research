#!/usr/bin/env python3
"""Self-contained verifier for Eisenstein Z[omega] norm, multiplicativity, and GLV splitting on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM  = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
G = (GX, GY)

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

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

def enorm(a, b):
    return a * a - a * b + b * b

rng = random.Random(220001)
for i in range(20):
    a, b, c, d = [rng.randrange(-10**18, 10**18) for _ in range(4)]
    # 1. Exact norm mod N using LAM as omega
    lhs = ((a + b * LAM) * (a + b * LAM * LAM)) % N
    assert lhs == enorm(a, b) % N
    # 2. Exact Eisenstein norm multiplicativity over Z
    e = a * c - b * d
    f = a * d + b * c - b * d
    assert enorm(a, b) * enorm(c, d) == enorm(e, f)
    # 3. GLV scalar splitting on secp256k1
    k1 = rng.randrange(1, 1 << 128)
    k2 = rng.randrange(1, 1 << 128)
    k = (k1 + k2 * LAM) % N
    phiG = ((BETA * GX) % P, GY)
    assert ec_mul(k, G) == ec_add(ec_mul(k1, G), ec_mul(k2, phiG))

print("PASS: Eisenstein Z[omega] norm, multiplicativity, and GLV splitting verified on 20/20 secp256k1 instances.")
