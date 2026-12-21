#!/usr/bin/env python3
"""Self-contained verifier for R202_j0.1: verifies secp256k1 pseudo-Mersenne
two-stage folding mod p = 2^256 - (2^32 + 977) on 20/20 512-bit field products."""

B = 1 << 256
C = (1 << 32) + 977
P = B - C
assert P == 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

for i in range(1, 21):
    x = (i * 0x123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF + 7) % P
    y = (i * 0xFEDCBA9876543210FEDCBA9876543210FEDCBA9876543210FEDCBA9876543210 + 13) % P
    prod = x * y
    h, l = divmod(prod, B)
    t = h * C + l
    assert (prod - t) == h * P
    h1, l1 = divmod(t, B)
    t2 = h1 * C + l1
    assert (prod - t2) == (h + h1) * P
    while t2 >= P:
        t2 -= P
    assert t2 == (x * y) % P

print("PASS: secp256k1 pseudo-Mersenne two-stage folding verified on 20/20 512-bit products.")
