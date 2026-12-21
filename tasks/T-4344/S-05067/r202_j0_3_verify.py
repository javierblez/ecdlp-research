#!/usr/bin/env python3
"""Self-contained verifier for R202_j0.3: verifies 128-bit limb Karatsuba multiplication
on 20/20 256-bit secp256k1 field elements."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
S = 1 << 128

for i in range(1, 21):
    x = (i * 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF + 7) % P
    y = (i * 0xFEDCBA9876543210FEDCBA9876543210FEDCBA9876543210FEDCBA9876543210 + 13) % P
    a1, a0 = divmod(x, S)
    b1, b0 = divmod(y, S)
    z2 = a1 * b1
    z0 = a0 * b0
    z1 = (a1 + a0) * (b1 + b0) - z2 - z0
    assert z2 * S * S + z1 * S + z0 == x * y

print("PASS: 128-bit limb Karatsuba product matches exact multiplication on 20/20 secp256k1 field elements.")
