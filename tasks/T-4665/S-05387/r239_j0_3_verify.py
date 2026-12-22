#!/usr/bin/env python3
"""Self-contained verifier for exact Pseudo-Mersenne folding on secp256k1 (2^256 - 2^32 - 977) and Curve25519 (2^255 - 19)."""
import random

CASES = [
    ("secp256k1", 1 << 256, (1 << 32) + 977),
    ("Curve25519", 1 << 255, 19),
]

rng = random.Random(239101)
for name, RAD, C in CASES:
    P = RAD - C
    for i in range(20):
        x_hi = rng.randrange(0, RAD)
        x_lo = rng.randrange(0, RAD)
        assert (x_hi * RAD + x_lo) % P == (C * x_hi + x_lo) % P
        x2, x1, x0 = rng.randrange(0, RAD), rng.randrange(0, RAD), rng.randrange(0, RAD)
        assert (x2 * RAD * RAD + x1 * RAD + x0) % P == (C * C * x2 + C * x1 + x0) % P
        a1, a0 = rng.randrange(0, RAD), rng.randrange(0, RAD)
        b1, b0 = rng.randrange(0, RAD), rng.randrange(0, RAD)
        lhs = ((a1 * RAD + a0) * (b1 * RAD + b0)) % P
        rhs = (a1 * b1 * C * C + (a1 * b0 + a0 * b1) * C + a0 * b0) % P
        assert lhs == rhs

print("PASS: Exact Pseudo-Mersenne single/double/product folding verified on 20/20 secp256k1 & Curve25519 instances.")
