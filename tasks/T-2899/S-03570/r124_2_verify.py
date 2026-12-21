#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R124.2 (Shamir 2-of-n Lagrange & proactive refresh)."""
import json
import random


def main():
    rng = random.Random(1242)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    for _ in range(200):
        a0, a1, b1 = rng.randrange(1, n), rng.randrange(1, n), rng.randrange(1, n)
        x1 = rng.randrange(1, n)
        x2 = rng.randrange(1, n)
        while x1 == x2:
            x2 = rng.randrange(1, n)
        y1, y2 = (a0 + a1 * x1) % n, (a0 + a1 * x2) % n
        a0_rec = ((x2 * y1 - x1 * y2) * pow(x2 - x1, -1, n)) % n
        assert a0_rec == a0
        y1p, y2p = (y1 + b1 * x1) % n, (y2 + b1 * x2) % n
        a0_ref = ((x2 * y1p - x1 * y2p) * pow(x2 - x1, -1, n)) % n
        assert a0_ref == a0
    print(json.dumps({"step": "R124.2", "trials": 200, "all_lagrange_and_refresh_ok": True}, indent=2))


if __name__ == "__main__":
    main()
