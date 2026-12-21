#!/usr/bin/env python3
"""R95.1 pure-Python stdlib verifier: Z[omega] norm-Euclidean bound u^2 - u*v + v^2 <= 3/4."""
import json, random

def main():
    rng = random.Random(9501)
    max_n = 0.0
    for _ in range(1000):
        u = rng.uniform(-0.5, 0.5); v = rng.uniform(-0.5, 0.5)
        val = u*u - u*v + v*v
        assert val <= 0.75 + 1e-12
        max_n = max(max_n, val)
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R95.1", "checks_passed": 1000, "max_norm": round(max_n, 6), "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
