#!/usr/bin/env python3
"""Self-contained verifier for R198_j0.1: verifies RFC 9380 Simplified SWU
quadratic-residue ratio g(x2) = Z^3 * u^6 * g(x1) on the secp256k1 3-isogenous
curve E': y^2 = x^3 + A'*x + B' over F_p for 20/20 inputs u."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (P - 11) % P  # RFC 9380 secp256k1 non-square Z = -11

assert pow(Z, (P - 1) // 2, P) == P - 1  # Z is non-square mod P

def g(x):
    return (pow(x, 3, P) + A * x + B) % P

for i in range(1, 21):
    u = i * 0x123456789ABCDEF + 3
    tv1 = (Z * Z * pow(u, 4, P) + Z * pow(u, 2, P)) % P
    assert tv1 != 0
    x1 = ((-B) * pow(A, -1, P) * (1 + pow(tv1, -1, P))) % P
    x2 = (Z * pow(u, 2, P) * x1) % P
    gx1 = g(x1)
    gx2 = g(x2)
    assert gx2 == (pow(Z, 3, P) * pow(u, 6, P) * gx1) % P
    # At least one of gx1, gx2 is a quadratic residue mod P
    l1 = pow(gx1, (P - 1) // 2, P)
    l2 = pow(gx2, (P - 1) // 2, P)
    assert l1 == 1 or l2 == 1

print("PASS: RFC 9380 secp256k1 SWU ratio g(x2)=Z^3*u^6*g(x1) and QR guarantee verified on 20/20 inputs.")
