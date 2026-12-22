#!/usr/bin/env python3
"""Self-contained verifier for R254_j0.1: exact secp256k1 single-fold Crandall pseudo-Mersenne reduction."""
import random

B = 1 << 256
C = (1 << 32) + 977
P = B - C
assert P == 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604341)
    for _ in range(100):
        a = rng.randrange(P)
        b = rng.randrange(P)
        x = a * b
        x_lo = x & (B - 1)
        x_hi = x >> 256
        assert x == x_lo + B * x_hi
        folded = x_lo + C * x_hi
        assert x - folded == x_hi * P
        assert folded % P == (a * b) % P
    print("SECP256K1_CRANDALL_FOLD=100/100")
    print("PASS: R254_j0.1 secp256k1 single-fold Crandall reduction congruence verified.")

if __name__ == "__main__":
    main()
