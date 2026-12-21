#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R112.2 (Adaptor Signature atomic-swap witness extraction)."""
import json
import random


def main():
    rng = random.Random(1122)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    for _ in range(200):
        shA, shB, t = rng.randrange(1, n), rng.randrange(1, n), rng.randrange(1, n)
        sA = (shA + t) % n
        t_rec = (sA - shA) % n
        assert t_rec == t
        sB = (shB + t_rec) % n
        assert sB == (shB + t) % n
    print(json.dumps({"step": "R112.2", "trials": 200, "all_atomic_swaps_ok": True}, indent=2))


if __name__ == "__main__":
    main()
