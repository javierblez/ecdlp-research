#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R105.1 (ECDSA nonce-reuse key recovery on secp256k1 order)."""
import json
import random


def main():
    rng = random.Random(1051)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    recovered = 0
    for _ in range(200):
        d = rng.randrange(1, n)
        k = rng.randrange(1, n)
        r = rng.randrange(1, n)
        z1 = rng.randrange(1, n)
        z2 = rng.randrange(1, n)
        while z1 == z2:
            z2 = rng.randrange(1, n)
        kinv = pow(k, -1, n)
        s1 = (kinv * (z1 + r * d)) % n
        s2 = (kinv * (z2 + r * d)) % n
        if s1 == s2:
            continue
        k_rec = ((z1 - z2) * pow(s1 - s2, -1, n)) % n
        d_rec = ((s2 * z1 - s1 * z2) * pow(r * (s1 - s2), -1, n)) % n
        assert k_rec == k and d_rec == d
        recovered += 1
    print(json.dumps({
        "step": "R105.1",
        "curve_order": "secp256k1",
        "trials_recovered": recovered,
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()
