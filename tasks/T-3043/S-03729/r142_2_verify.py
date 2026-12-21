#!/usr/bin/env python3
import random, math

def egcd(a, b):
    if b == 0: return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y

def main():
    rng = random.Random(20261422)
    pairs = [(7, 11), (13, 17), (19, 23), (29, 31), (49, 25), (101, 103)]
    for n1, n2 in pairs:
        g, u, v = egcd(n1, n2)
        assert g == 1 and u * n1 + v * n2 == 1
        for _ in range(50):
            d1, d2 = rng.randrange(n1), rng.randrange(n2)
            x = (d1 + n1 * u * (d2 - d1)) % (n1 * n2)
            assert x % n1 == d1 and x % n2 == d2
    print("PASS: R142.2 verified 300/300 Bezout CRT recombinations across 6 coprime modulus pairs")

if __name__ == "__main__":
    main()
