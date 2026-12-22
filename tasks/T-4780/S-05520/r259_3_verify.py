#!/usr/bin/env python3
"""Self-contained verifier for R259.3: exact mod-n Pollard discrete-log extraction over secp256k1 order n."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def main():
    rng = random.Random(202604373)
    for _ in range(100):
        d = rng.randrange(1, N)
        b1 = rng.randrange(1, N)
        b2 = rng.randrange(1, N)
        while b2 == b1:
            b2 = rng.randrange(1, N)
        a1 = rng.randrange(1, N)
        a2 = (a1 + (b1 - b2) * d) % N
        m = ((a1 - a2) + (b1 - b2) * d) // N
        assert (a1 - a2) + (b1 - b2) * d == m * N
        b_inv = pow((b1 - b2) % N, -1, N)
        q = (b_inv * (b1 - b2) - 1) // N
        assert b_inv * (b1 - b2) == 1 + q * N
        assert d + b_inv * (a1 - a2) == (b_inv * m - q * d) * N
        assert (-b_inv * (a1 - a2)) % N == d
    print("POLLARD_DLOG_EXTRACT=100/100")
    print("PASS: R259.3 exact mod-n Pollard discrete-log extraction verified.")

if __name__ == "__main__":
    main()
