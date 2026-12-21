#!/usr/bin/env python3
"""R119.1 pure-Python stdlib verifier: Pohlig-Hellman subgroup projection in Z/NZ."""
import json, random

def main():
    rng = random.Random(11901)
    checks = 0
    for N, q in [(210, 7), (2310, 11), (30030, 13), (510510, 17)]:
        for _ in range(50):
            x = rng.randrange(N)
            lhs = ((N // q) * x) % N
            rhs = ((x % q) * (N // q)) % N
            assert lhs == rhs
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R119.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
