#!/usr/bin/env python3
"""R90.2 pure-Python stdlib verifier: Montgomery REDC soundness and product-form preservation."""
import json, random

def main():
    rng = random.Random(9002)
    checks = 0
    for p in [65537, 2147483647, (1 << 61) - 1, (1 << 127) - 1]:
        R = 1 << (p.bit_length() + 1)
        R_inv = pow(R, -1, p)
        p_inv_neg = (-pow(p, -1, R)) % R
        for _ in range(50):
            a = rng.randrange(p); b = rng.randrange(p)
            A = (a * R) % p; B = (b * R) % p
            T = A * B
            m = (T * p_inv_neg) % R
            U = (T + m * p) // R
            assert U % p == (a * b * R) % p
            checks += 1
    print("ECDLP_RESULT_JSON=" + json.dumps({"step": "R90.2", "checks_passed": checks, "no_sub_sqrt_claim": True}))

if __name__ == "__main__":
    main()
