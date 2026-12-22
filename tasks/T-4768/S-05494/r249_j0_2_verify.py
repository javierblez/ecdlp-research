#!/usr/bin/env python3
"""Self-contained verifier for R249_j0.2: free conjugation inversion in cyclotomic subgroup of quadratic extension."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
V = P - 1  # -1 mod P

def main():
    rng = random.Random(202604292)
    checked = 0
    for _ in range(100):
        t = rng.randrange(1, P)
        den = (1 + t * t) % P
        if den == 0: continue
        inv_den = pow(den, -1, P)
        a = ((1 - t * t) * inv_den) % P
        b = (2 * t * inv_den) % P
        assert (a * a - V * b * b) % P == 1
        re = (a * a - V * b * b) % P
        im = (a * (-b) + b * a) % P
        assert re == 1 and im == 0
        checked += 1
    print(f"CYCLOTOMIC_CONJ_INV_CHECKS={checked}/100")
    print("PASS: R249_j0.2 free conjugation inversion in cyclotomic subgroup verified.")

if __name__ == "__main__":
    main()
