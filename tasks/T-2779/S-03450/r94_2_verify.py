#!/usr/bin/env python3
"""R94.2 pure-Python stdlib verifier: Exact binary NAF construction & weight bound 2*wt <= L+1."""
import json, random

def to_naf(k):
    ds = []
    while k > 0:
        if k & 1:
            d = 2 - (k % 4)
            k -= d
        else:
            d = 0
        ds.append(d)
        k >>= 1
    return ds

def main():
    rng = random.Random(9402)
    checks = 0
    for _ in range(500):
        k = rng.randrange(1, 1 << 64)
        ds = to_naf(k)
        # Reconstruct
        val = sum(d * (1 << i) for i, d in enumerate(ds))
        assert val == k
        # Check NAF non-adjacency & weight bound
        for i in range(len(ds) - 1):
            assert ds[i] == 0 or ds[i + 1] == 0
        wt = sum(1 for d in ds if d != 0)
        assert 2 * wt <= len(ds) + 1
        checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R94.2", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
