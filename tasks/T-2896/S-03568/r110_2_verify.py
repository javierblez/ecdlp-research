#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R110.2 (Chaum-Pedersen DLEQ special soundness)."""
import json
import random


def main():
    rng = random.Random(1102)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    extracted = 0
    for _ in range(200):
        x = rng.randrange(1, n)
        k = rng.randrange(1, n)
        e1 = rng.randrange(1, n)
        e2 = rng.randrange(1, n)
        while e1 == e2:
            e2 = rng.randrange(1, n)
        s1 = (k + e1 * x) % n
        s2 = (k + e2 * x) % n
        x_rec = ((s1 - s2) * pow(e1 - e2, -1, n)) % n
        assert x_rec == x
        extracted += 1
    print(json.dumps({"step": "R110.2", "extracted": extracted, "all_exact": True}, indent=2))


if __name__ == "__main__":
    main()
