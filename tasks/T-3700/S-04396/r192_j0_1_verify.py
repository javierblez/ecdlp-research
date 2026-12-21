#!/usr/bin/env python3
"""Self-contained verifier for R192_j0.1: verifies 256-bit Montgomery REDC
multiplication on secp256k1 prime P for 20/20 random field pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 1 << 256
MASK = R - 1
N_PRIME = (-pow(P, -1, R)) % R
assert (P * N_PRIME) % R == R - 1

def redc(T):
    m = ((T & MASK) * N_PRIME) & MASK
    u = T + m * P
    assert u % R == 0 and u < 2 * R * P
    t = u >> 256
    return t - P if t >= P else t

R2 = (R * R) % P
for i in range(1, 21):
    a = (i * 0x112233445566778899AABBCCDDEEFF + 7) % P
    b = (i * 0xFFEEDDCCBBAA998877665544332211 + 19) % P
    aR = redc(a * R2)
    bR = redc(b * R2)
    abR = redc(aR * bR)
    ab = redc(abR)
    assert ab == (a * b) % P

print("PASS: 256-bit Montgomery REDC matched exact secp256k1 field multiplication on 20/20 pairs.")
