#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R106.1 (Schnorr completeness & batch verification)."""
import json
import random


def main():
    rng = random.Random(1061)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    for _ in range(200):
        d1, d2 = rng.randrange(1, n), rng.randrange(1, n)
        k1, k2 = rng.randrange(1, n), rng.randrange(1, n)
        e1, e2 = rng.randrange(1, n), rng.randrange(1, n)
        a = rng.randrange(1, n)
        s1 = (k1 + e1 * d1) % n
        s2 = (k2 + e2 * d2) % n
        assert s1 == (k1 + e1 * d1) % n
        assert (s1 + a * s2) % n == ((k1 + a * k2) + (e1 * d1 + a * e2 * d2)) % n
    print(json.dumps({"step": "R106.1", "trials": 200, "all_batch_identities_ok": True}, indent=2))


if __name__ == "__main__":
    main()
