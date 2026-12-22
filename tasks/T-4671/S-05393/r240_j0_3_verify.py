#!/usr/bin/env python3
"""Self-contained verifier for exact 256-bit secp256k1 GLV Babai-rounded lattice decomposition (|k1|, |k2| < 2^128)."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM  = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
G = (GX, GY)
phiG = ((BETA * GX) % P, GY)

# Exact short GLV lattice basis for secp256k1: a1 + b1*LAM ≡ 0 (mod N), a2 + b2*LAM ≡ 0 (mod N)
a1 = 0x3086d221a7d46bcde86c90e49284eb15
b1 = -0xe4437ed6010e88286f547fa90abfe4c3
a2 = 0x114ca50f7a8e2f3f657c1108d9d44cfd8
b2 = 0x3086d221a7d46bcde86c90e49284eb15
assert (a1 + b1 * LAM) % N == 0
assert (a2 + b2 * LAM) % N == 0
assert a1 * b2 - a2 * b1 == N

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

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

def ec_mul_signed(k, Q):
    if k < 0:
        Q = ec_neg(Q); k = -k
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

def round_div(num, den):
    return (num + den // 2) // den

rng = random.Random(240101)
for i in range(20):
    k = rng.randrange(1, N)
    c1 = round_div(b2 * k, N)
    c2 = round_div(-b1 * k, N)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    assert (k1 + k2 * LAM) % N == k
    assert abs(k1) < (1 << 128) and abs(k2) < (1 << 128)
    assert ec_add(ec_mul_signed(k1, G), ec_mul_signed(k2, phiG)) == ec_mul_signed(k, G)

print("PASS: Exact 256-bit secp256k1 GLV Babai lattice decomposition (|k1|,|k2| < 2^128) verified on 20/20 scalars.")
