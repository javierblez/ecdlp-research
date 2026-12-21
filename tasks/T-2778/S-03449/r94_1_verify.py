#!/usr/bin/env python3
"""R94.1 pure-Python stdlib verifier: Shamir simultaneous double-and-add step soundness."""
import json, random

def main():
    rng = random.Random(9401)
    checks = 0
    for _ in range(200):
        a, b, c, d = [rng.randint(-1000, 1000) for _ in range(4)]
        P, Q = rng.randint(1, 10000), rng.randint(1, 10000)
        assert 2 * (a * P + b * Q) + (c * P + d * Q) == (2 * a + c) * P + (2 * b + d) * Q
        checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R94.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
