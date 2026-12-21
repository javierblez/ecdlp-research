#!/usr/bin/env python3
import random

def main():
    rng = random.Random(20261252)
    for _ in range(500):
        a, b = rng.randrange(-1000, 1001), rng.randrange(-1000, 1001)
        norm = a * a - a * b + b * b
        assert 4 * norm == (2 * a - b) ** 2 + 3 * b * b
        assert norm >= 0
    print("PASS: R125.2 verified Eisenstein norm identity & positive-definiteness across 500 random (a, b) pairs")

if __name__ == "__main__":
    main()
