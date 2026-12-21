#!/usr/bin/env python3
"""Self-contained verifier for R198_j0.2: verifies denominator-cleared homogeneous
RFC 9380 Simplified SWU ratio on 20/20 secp256k1 3-isogenous curve inputs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (P - 11) % P

for i in range(1, 21):
    u = i * 0x123456789ABCDEF + 7
    D = (A * (Z * Z * pow(u, 4, P) + Z * pow(u, 2, P))) % P
    N1 = (-B * (Z * Z * pow(u, 4, P) + Z * pow(u, 2, P) + 1)) % P
    N2 = (Z * pow(u, 2, P) * N1) % P
    lhs = (pow(N2, 3, P) + A * N2 * pow(D, 2, P) + B * pow(D, 3, P)) % P
    rhs = (pow(Z, 3, P) * pow(u, 6, P) * (pow(N1, 3, P) + A * N1 * pow(D, 2, P) + B * pow(D, 3, P))) % P
    assert lhs == rhs

print("PASS: Homogeneous denominator-cleared SWU ratio verified on 20/20 secp256k1 inputs.")
