#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R108.2 (Pedersen binding-to-ECDLP extraction)."""
import json
import random


def main():
    rng = random.Random(1082)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    extracted = 0
    for _ in range(200):
        h_dlog = rng.randrange(2, n - 1)
        m1, r1 = rng.randrange(1, n), rng.randrange(1, n)
        r2 = rng.randrange(1, n)
        while r2 == r1:
            r2 = rng.randrange(1, n)
        # Collision: m1 + r1*h = m2 + r2*h => m2 = m1 + (r1 - r2)*h mod n
        m2 = (m1 + (r1 - r2) * h_dlog) % n
        h_rec = ((m1 - m2) * pow(r2 - r1, -1, n)) % n
        assert h_rec == h_dlog
        extracted += 1
    print(json.dumps({"step": "R108.2", "extracted": extracted, "all_exact": True}, indent=2))


if __name__ == "__main__":
    main()
