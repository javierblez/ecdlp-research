#!/usr/bin/env python3
"""Self-contained verifier for R198_j0.3: verifies SWU remainder vanishing on 20/20 secp256k1 inputs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
B = 1771
Z = (P - 11) % P

for i in range(1, 21):
    u = i * 0x123456789ABCDEF + 11
    t = (Z * Z * pow(u, 4, P) + Z * pow(u, 2, P)) % P
    x1 = (-B * (t + 1) * pow(A * t, -1, P)) % P
    rem = (t * (((1 - pow(Z, 3, P) * pow(u, 6, P)) * B) + ((Z * pow(u, 2, P) - pow(Z, 3, P) * pow(u, 6, P)) * A * x1))) % P
    assert rem == 0

print("PASS: SWU remainder vanishes identically on 20/20 secp256k1 RFC 9380 inputs.")
