#!/usr/bin/env python3
"""Self-contained verifier for Curve25519 x-only Montgomery differential doubling (A=486662, a24=121666)."""
import random

P = (1 << 255) - 19
A = 486662
A24 = (A + 2) // 4  # 121666

def mont_dbl_xz(X, Z):
    s = (X + Z) % P
    d = (X - Z) % P
    ss = (s * s) % P
    dd = (d * d) % P
    diff = (ss - dd) % P
    X2 = (ss * dd) % P
    Z2 = (diff * (dd + A24 * diff)) % P
    return X2, Z2

def affine_dbl_x(x, y):
    # Curve: y^2 = x^3 + A*x^2 + x
    lam = ((3 * x * x + 2 * A * x + 1) * pow(2 * y, -1, P)) % P
    return (lam * lam - A - 2 * x) % P

rng = random.Random(228101)
found = 0
while found < 20:
    x = rng.randrange(2, P)
    rhs = (pow(x, 3, P) + A * x * x + x) % P
    if pow(rhs, (P - 1) // 2, P) != 1:
        continue
    # Curve25519 p ≡ 5 (mod 8) sqrt
    y = pow(rhs, (P + 3) // 8, P)
    if (y * y) % P != rhs:
        y = (y * pow(2, (P - 1) // 4, P)) % P
    assert (y * y) % P == rhs
    Z = rng.randrange(1, P)
    X = (x * Z) % P
    X2, Z2 = mont_dbl_xz(X, Z)
    x2_mont = (X2 * pow(Z2, -1, P)) % P
    x2_aff = affine_dbl_x(x, y)
    assert x2_mont == x2_aff
    found += 1

print("PASS: Curve25519 x-only Montgomery doubling (A=486662, a24=121666) matches affine doubling on 20/20 points.")
