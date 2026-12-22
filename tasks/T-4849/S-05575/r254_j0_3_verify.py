#!/usr/bin/env python3
"""Self-contained verifier for R254_j0.3: libsecp256k1 c = 2^32 + 977 shift-add splitting."""
import random

B = 1 << 256
S = 1 << 32
R0 = 977
C = S + R0
P = B - C

def main():
    rng = random.Random(202604343)
    for _ in range(100):
        a = rng.randrange(P)
        b = rng.randrange(P)
        x = a * b
        x_lo, x_hi = x & (B - 1), x >> 256
        f1 = x_lo + (x_hi << 32) + R0 * x_hi
        assert f1 == x_lo + C * x_hi
        y_lo, y_hi = f1 & (B - 1), f1 >> 256
        f2 = y_lo + (y_hi << 32) + R0 * y_hi
        canon = f2 - P if f2 >= P else f2
        assert canon == (a * b) % P
    print("SECP256K1_SHIFT_ADD_SPLIT=100/100")
    print("PASS: R254_j0.3 libsecp256k1 c = 2^32 + 977 shift-add splitting verified.")

if __name__ == "__main__":
    main()
