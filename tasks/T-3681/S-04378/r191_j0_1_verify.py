#!/usr/bin/env python3
"""Self-contained verifier for R191_j0.1: verifies 2-limb Karatsuba multiplication
against exact 256-bit secp256k1 field multiplication on 20/20 pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 1 << 128
MASK = R - 1

for i in range(1, 21):
    x = (i * 0x123456789ABCDEF0123456789ABCDEF + 7) % P
    y = (i * 0xFEDCBA9876543210FEDCBA987654321 + 19) % P
    a1, a0 = x >> 128, x & MASK
    b1, b0 = y >> 128, y & MASK
    z2 = a1 * b1
    z0 = a0 * b0
    z1 = (a1 + a0) * (b1 + b0) - z2 - z0
    prod = (z2 * R * R + z1 * R + z0) % P
    assert prod == (x * y) % P

print("PASS: 2-limb Karatsuba multiplication matched exact 256-bit secp256k1 field products on 20/20 pairs.")
