#!/usr/bin/env python3
"""Self-contained verifier for R269_j0.1: unitary closure of cyclotomic subgroup on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def cayley_unit(rng, p):
    while True:
        t = rng.randrange(1, p)
        den = (1 + t * t) % p
        if den != 0:
            inv = pow(den, -1, p)
            return ((1 - t * t) * inv) % p, (2 * t * inv) % p

def main():
    rng = random.Random(202604491)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        v = p - 1  # -1 mod p
        for _ in range(100):
            a1, b1 = cayley_unit(rng, p)
            a2, b2 = cayley_unit(rng, p)
            assert (a1 * a1 - v * b1 * b1) % p == 1
            assert (a2 * a2 - v * b2 * b2) % p == 1
            a3 = (a1 * a2 + v * b1 * b2) % p
            b3 = (a1 * b2 + b1 * a2) % p
            assert (a3 * a3 - v * b3 * b3) % p == 1
        print(f"{name}: CYCLOTOMIC_UNITARY_CLOSURE=100/100")
    print("PASS: R269_j0.1 cyclotomic unitary closure verified on BLS12-381 and secp256k1.")

if __name__ == "__main__":
    main()
