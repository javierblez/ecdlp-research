#!/usr/bin/env python3
"""Self-contained verifier for R264_j0.2: cleared-denominator SVDW RHS pair product on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604442)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        for _ in range(100):
            x1 = rng.randrange(1, p)
            x2 = (-1 - x1) % p
            z = (x1 - x2) % p
            lhs = (64 * (pow(x1, 3, p) + b) * (pow(x2, 3, p) + b)) % p
            rhs = (pow(1 - z * z, 3, p) - 16 * b * (1 + 3 * z * z) + 64 * b * b) % p
            assert lhs == rhs
        print(f"{name}: SVDW_RHS_PAIR_PROD=100/100")
    print("PASS: R264_j0.2 cleared-denominator SVDW RHS pair product verified.")

if __name__ == "__main__":
    main()
