#!/usr/bin/env python3
"""R90.1 pure-Python stdlib verifier: Pseudo-Mersenne p = 2^k - c folding congruence & bound."""
import json, random

def main():
    rng = random.Random(9001)
    checks = 0
    for k, c in [(32, 5), (44, 17), (52, 47), (64, 59), (128, 159), (255, 19)]:
        p = (1 << k) - c
        mask = (1 << k) - 1
        for _ in range(50):
            x = rng.randrange(p); y = rng.randrange(p)
            prod = x * y
            lo = prod & mask; hi = prod >> k
            folded = lo + c * hi
            assert folded % p == prod % p
            assert folded < (c + 1) * (1 << k)
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R90.1", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
