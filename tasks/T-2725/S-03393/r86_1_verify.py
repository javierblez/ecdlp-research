#!/usr/bin/env python3
"""R86.1 verifier: Eisenstein norm nonnegativity, multiplicativity, and G_6 orbit invariance."""
import json, random

def N(a, b):
    return a * a - a * b + b * b

def main():
    rng = random.Random(8601)
    checks = 0
    for _ in range(500):
        a, b = rng.randint(-1000, 1000), rng.randint(-1000, 1000)
        c, d = rng.randint(-1000, 1000), rng.randint(-1000, 1000)
        assert N(a, b) >= 0
        assert N(a * c - b * d, a * d + b * c - b * d) == N(a, b) * N(c, d)
        assert N(-b, a - b) == N(a, b) and N(-a, -b) == N(a, b)
        checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R86.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
