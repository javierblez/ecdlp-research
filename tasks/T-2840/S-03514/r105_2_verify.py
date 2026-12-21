#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R105.2 (ECDSA affine-nonce LCG key recovery on secp256k1 order)."""
import json
import random


def main():
    rng = random.Random(1052)
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    recovered = 0
    for _ in range(200):
        d = rng.randrange(1, n)
        k1 = rng.randrange(1, n)
        a = rng.randrange(2, n)
        b = rng.randrange(1, n)
        k2 = (a * k1 + b) % n
        r1 = rng.randrange(1, n)
        r2 = rng.randrange(1, n)
        z1 = rng.randrange(1, n)
        z2 = rng.randrange(1, n)
        s1 = (pow(k1, -1, n) * (z1 + r1 * d)) % n
        s2 = (pow(k2, -1, n) * (z2 + r2 * d)) % n
        den = (s1 * r2 - a * s2 * r1) % n
        if den == 0:
            continue
        num = (a * s2 * z1 - s1 * z2 + s1 * s2 * b) % n
        d_rec = (num * pow(den, -1, n)) % n
        assert d_rec == d
        recovered += 1
    print(json.dumps({
        "step": "R105.2",
        "curve_order": "secp256k1",
        "trials_recovered": recovered,
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()
