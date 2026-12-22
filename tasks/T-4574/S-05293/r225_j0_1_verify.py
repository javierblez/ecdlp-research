#!/usr/bin/env python3
"""Self-contained verifier for j=0 Jacobian point doubling (a=0, y^2=x^3+7) on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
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

def jac_dbl(X, Y, Z):
    M = (3 * X * X) % P
    S = (4 * X * Y * Y) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, P)) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)

rng = random.Random(225101)
for i in range(20):
    k = rng.randrange(1, N)
    x, y = ec_mul(k, G)
    Z = rng.randrange(1, P)
    X = (x * Z * Z) % P
    Y = (y * Z * Z * Z) % P
    assert (Y * Y - (pow(X, 3, P) + B * pow(Z, 6, P))) % P == 0
    X3, Y3, Z3 = jac_dbl(X, Y, Z)
    assert (Y3 * Y3 - (pow(X3, 3, P) + B * pow(Z3, 6, P))) % P == 0
    # Convert back to affine and match ec_add((x,y), (x,y))
    zi = pow(Z3, -1, P)
    x3_aff = (X3 * zi * zi) % P
    y3_aff = (Y3 * zi * zi * zi) % P
    assert (x3_aff, y3_aff) == ec_add((x, y), (x, y))

print("PASS: Exact j=0 Jacobian point doubling curve-preservation and affine equivalence verified on 20/20 secp256k1 points.")
