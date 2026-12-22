#!/usr/bin/env python3
"""Self-contained verifier for R254.3: two-signature secret-key elimination in ECDSA HNP."""
import random

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def main():
    rng = random.Random(202604323)
    for _ in range(100):
        d = rng.randrange(1, N)
        vals = []
        for _ in range(2):
            k = rng.randrange(1, N)
            h = rng.randrange(1, N)
            r = rng.randrange(1, N)
            s = (pow(k, -1, N) * (h + r * d)) % N
            s_inv = pow(s, -1, N)
            m = (s * k - (h + r * d)) // N
            q = (s_inv * s - 1) // N
            t = s_inv * r
            u = s_inv * h
            c = s_inv * m - q * k
            assert k - t * d - u == c * N
            vals.append((k, t, u, c))
        (k1, t1, u1, c1), (k2, t2, u2, c2) = vals
        assert t2 * (k1 - u1) - t1 * (k2 - u2) == (t2 * c1 - t1 * c2) * N
    print("KEY_ELIMINATION_PAIRS=100/100")
    print("PASS: R254.3 two-signature HNP key elimination verified.")

if __name__ == "__main__":
    main()
