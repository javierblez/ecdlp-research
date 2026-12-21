#!/usr/bin/env python3
"""Self-contained verifier for R194_j0.1: verifies Weierstrass isomorphism
(x, y) -> (u^2*x, u^3*y) from secp256k1 (y^2 = x^3 + 7) to y'^2 = x'^3 + 7*u^6 for 20 values of u."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

for i in range(1, 21):
    u = (i * 0x1234567 + 3) % P
    xp = (pow(u, 2, P) * GX) % P
    yp = (pow(u, 3, P) * GY) % P
    bp = (pow(u, 6, P) * B) % P
    assert (yp * yp - pow(xp, 3, P) - bp) % P == 0

print("PASS: Weierstrass isomorphism scaling (u^2*x, u^3*y) verified on 20/20 secp256k1 twists.")
