#!/usr/bin/env python3
import random

def main():
    rng = random.Random(20261432)
    for _ in range(500):
        X = rng.randrange(1, 500)
        x0 = rng.randrange(-X, X + 1)
        c0, c1, c2 = [rng.randrange(-1000, 1001) for _ in range(3)]
        lhs = (c0 + c1 * x0 + c2 * x0 * x0) ** 2
        rhs = 3 * (c0 ** 2 + (c1 * X) ** 2 + (c2 * X * X) ** 2)
        assert lhs <= rhs
    print("PASS: R143.2 verified 3-term Cauchy-Schwarz Coppersmith evaluation bound across 500 random polynomials")

if __name__ == "__main__":
    main()
