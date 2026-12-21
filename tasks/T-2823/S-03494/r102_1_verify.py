#!/usr/bin/env python3
"""R102.1 pure-Python stdlib verifier: Montgomery ladder difference invariant across 500 64-bit scalars."""
import json, random

def main():
    rng = random.Random(10201)
    P = 1234567
    for _ in range(500):
        k = rng.randrange(1, 1 << 64)
        R0, R1 = 0, P
        for bit in bin(k)[2:]:
            assert R1 - R0 == P
            if bit == '0':
                R0, R1 = 2 * R0, R0 + R1
            else:
                R0, R1 = R0 + R1, 2 * R1
            assert R1 - R0 == P
        assert R0 == k * P
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R102.1", "checks_passed": 500, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
