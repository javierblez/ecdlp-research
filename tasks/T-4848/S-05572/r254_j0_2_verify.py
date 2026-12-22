#!/usr/bin/env python3
"""Self-contained verifier for R254_j0.2: two-fold Crandall pseudo-Mersenne reduction into [0, 2*p) on secp256k1."""
import random

B = 1 << 256
C = (1 << 32) + 977
P = B - C

def main():
    rng = random.Random(202604342)
    for _ in range(100):
        a = rng.randrange(P)
        b = rng.randrange(P)
        x = a * b
        x_lo, x_hi = x & (B - 1), x >> 256
        f1 = x_lo + C * x_hi
        y_lo, y_hi = f1 & (B - 1), f1 >> 256
        f2 = y_lo + C * y_hi
        assert x - f2 == (x_hi + y_hi) * P
        assert 0 <= f2 < 2 * P
        canon = f2 - P if f2 >= P else f2
        assert canon == (a * b) % P
    print("SECP256K1_CRANDALL_DOUBLE_FOLD=100/100")
    print("PASS: R254_j0.2 two-fold Crandall reduction into [0, 2*p) verified on secp256k1.")

if __name__ == "__main__":
    main()
