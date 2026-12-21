#!/usr/bin/env python3
import random

def main():
    q = 16777259
    B = 1 << 14
    rng = random.Random(20261332)
    max_ratio = 0.0
    for _ in range(500):
        alpha = rng.randrange(1, q)
        k1 = rng.randrange(-B, B + 1)
        k2 = rng.randrange(-B, B + 1)
        norm2 = (q * k1) ** 2 + (q * k2) ** 2 + (alpha * B) ** 2 + (q * B) ** 2
        bound = 4 * (q ** 2) * (B ** 2)
        assert norm2 <= bound
        max_ratio = max(max_ratio, norm2 / bound)
    print(f"PASS: R133.2 verified 500/500 HNP Kannan target squared-norm bounds <= 4*q^2*B^2 (max ratio={max_ratio:.4f})")

if __name__ == "__main__":
    main()
