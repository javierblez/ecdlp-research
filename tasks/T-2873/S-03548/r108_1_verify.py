#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R108.1 (Pedersen commitment homomorphism)."""
import json
import random


def main():
    rng = random.Random(1081)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    h_dlog = rng.randrange(2, n - 1)
    for _ in range(200):
        m1, m2 = rng.randrange(1, n), rng.randrange(1, n)
        r1, r2 = rng.randrange(1, n), rng.randrange(1, n)
        c1 = (m1 + r1 * h_dlog) % n
        c2 = (m2 + r2 * h_dlog) % n
        assert (c1 + c2) % n == ((m1 + m2) + (r1 + r2) * h_dlog) % n
    print(json.dumps({"step": "R108.1", "trials": 200, "all_homomorphic_ok": True}, indent=2))


if __name__ == "__main__":
    main()
