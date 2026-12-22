#!/usr/bin/env python3
"""Self-contained verifier for R257_j0.2: inverse j=0 Weierstrass-to-Hessian map on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604372)
    for name, p in [("secp256k1", P_SECP), ("BLS12-381", P_BLS12)]:
        for _ in range(50):
            d = rng.randrange(1, p)
            x = rng.randrange(1, p)
            y = rng.randrange(1, p)
            lhs = (pow(36 * d + y, 3, p) + pow(36 * d - y, 3, p) + d * pow(-6 * x, 3, p)) % p
            rhs = (216 * d * (y * y - (pow(x, 3, p) - 432 * d * d))) % p
            assert lhs == rhs
        print(f"{name}: WEIERSTRASS_TO_HESSIAN=50/50")
    print("PASS: R257_j0.2 inverse Weierstrass-to-Hessian map verified.")

if __name__ == "__main__":
    main()
