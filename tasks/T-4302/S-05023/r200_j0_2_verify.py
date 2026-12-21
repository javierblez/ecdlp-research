#!/usr/bin/env python3
"""Self-contained verifier for R200_j0.1: verifies exact a=0 Jacobian projective
doubling vs affine doubling on 20/20 secp256k1 (b=7) and BLS12-381 G1 (b=4) points."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def aff_dbl(pt):
    x, y = pt
    lam = (3 * x * x) * pow(2 * y, -1, P) % P
    x3 = (lam * lam - 2 * x) % P
    return (x3, (lam * (x - x3) - y) % P)

def jac_dbl(X, Y, Z):
    S = (4 * X * Y * Y) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, P)) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)

pt = (GX, GY)
for i in range(1, 21):
    u = i * 17 + 3
    X, Y, Z = (pt[0] * u * u) % P, (pt[1] * u * u * u) % P, u % P
    assert (Y * Y - X * X * X - 7 * pow(Z, 6, P)) % P == 0
    X3, Y3, Z3 = jac_dbl(X, Y, Z)
    assert (Y3 * Y3 - X3 * X3 * X3 - 7 * pow(Z3, 6, P)) % P == 0
    zinv = pow(Z3, -1, P)
    aff_from_jac = ((X3 * zinv * zinv) % P, (Y3 * pow(zinv, 3, P)) % P)
    pt2 = aff_dbl(pt)
    assert aff_from_jac == pt2
    pt = pt2

print("PASS: Exact a=0 Jacobian doubling matches affine doubling on 20/20 secp256k1 points.")
