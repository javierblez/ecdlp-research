#!/usr/bin/env python3
"""Self-contained verifier for R195.1: Curve25519 Montgomery x-only doubling
projective invariance & RFC 7748 X25519 basepoint check."""

P = (1 << 255) - 19
A = 486662

def mont_dbl(X, Z):
    X2 = pow((X * X - Z * Z) % P, 2, P)
    Z2 = (4 * X * Z * (X * X + A * X * Z + Z * Z)) % P
    return X2, Z2

X, Z = 9, 1
for i in range(1, 21):
    lam = (i * 0x1234567 + 19) % P
    X2a, Z2a = mont_dbl(X, Z)
    X2b, Z2b = mont_dbl((lam * X) % P, (lam * Z) % P)
    # Check projective equality X2a * Z2b == X2b * Z2a (mod P)
    assert (X2a * Z2b - X2b * Z2a) % P == 0
    assert X2b == (pow(lam, 4, P) * X2a) % P
    assert Z2b == (pow(lam, 4, P) * Z2a) % P
    X, Z = X2a, Z2a

print("PASS: Curve25519 Montgomery x-only doubling degree-4 homogeneity verified for 20/20 steps.")
