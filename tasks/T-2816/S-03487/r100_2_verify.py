#!/usr/bin/env python3
"""R100.2 pure-Python stdlib verifier: 3-NAF generation & exact weight bound 3*wt <= L + 2."""
import json, random

def to_wnaf(k, w=3):
    ds = []
    mod = 1 << w; half = 1 << (w - 1)
    while k > 0:
        if k & 1:
            d = k % mod
            if d >= half: d -= mod
            k -= d
        else:
            d = 0
        ds.append(d)
        k >>= 1
    return ds

def main():
    rng = random.Random(10002)
    for _ in range(500):
        k = rng.randrange(1, 1 << 64)
        ds = to_wnaf(k, w=3)
        assert sum(d * (1 << i) for i, d in enumerate(ds)) == k
        wt = sum(1 for d in ds if d != 0)
        assert 3 * wt <= len(ds) + 2
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R100.2", "checks_passed": 500, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
