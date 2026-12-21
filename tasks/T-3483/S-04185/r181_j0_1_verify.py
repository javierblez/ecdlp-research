#!/usr/bin/env python3
"""Self-contained verifier for R181_j0.1: Jacobian projective doubling & scaling
invariance on 20/20 256-bit secp256k1 points (Y^2 = X^3 + 7*Z^6)."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def jac_dbl(X, Y, Z):
    # Complete-for-a=0 Jacobian doubling: M = 3*X^2, S = 4*X*Y^2
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)

pt = (GX, GY, 1)
for i in range(1, 21):
    X, Y, Z = pt
    assert (Y * Y - X * X * X - B * pow(Z, 6, P)) % P == 0
    lam = (i * 0x1234567 + 13) % P
    Xs, Ys, Zs = (lam*lam*X) % P, (pow(lam, 3, P)*Y) % P, (lam*Z) % P
    assert (Ys * Ys - Xs * Xs * Xs - B * pow(Zs, 6, P)) % P == 0
    pt = jac_dbl(X, Y, Z)

print("PASS: secp256k1 Jacobian doubling & weighted scaling invariance verified for 20/20 steps.")
