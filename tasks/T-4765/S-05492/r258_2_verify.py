#!/usr/bin/env python3
"""Self-contained verifier for R258.2: unique discrete-log root per non-parallel GGM collision pair over secp256k1 order n."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def main():
    rng = random.Random(202604362)
    for _ in range(100):
        x = rng.randrange(1, N)
        b1 = rng.randrange(1, N)
        b2 = rng.randrange(1, N)
        while b2 == b1:
            b2 = rng.randrange(1, N)
        a1 = rng.randrange(1, N)
        a2 = (a1 + (b1 - b2) * x) % N
        m = ((a1 + b1 * x) - (a2 + b2 * x)) // N
        assert (a1 + b1 * x) - (a2 + b2 * x) == m * N
        b_inv = pow((b1 - b2) % N, -1, N)
        q = (b_inv * (b1 - b2) - 1) // N
        assert b_inv * (b1 - b2) == 1 + q * N
        assert x + b_inv * (a1 - a2) == (b_inv * m - q * x) * N
        x_rec = (-b_inv * (a1 - a2)) % N
        assert x_rec == x
    print("GGM_UNIQUE_ROOT_CHECKS=100/100")
    print("PASS: R258.2 unique GGM collision root extraction verified on secp256k1 order n.")

if __name__ == "__main__":
    main()
