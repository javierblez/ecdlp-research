#!/usr/bin/env python3
"""Self-contained verifier for R256_j0.1: Karatsuba 3-mul F_{p^2} arithmetic on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604361)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        for _ in range(100):
            a0, a1 = rng.randrange(p), rng.randrange(p)
            b0, b1 = rng.randrange(p), rng.randrange(p)
            # Schoolbook 4-mul
            c0_sb = (a0 * b0 - a1 * b1) % p
            c1_sb = (a0 * b1 + a1 * b0) % p
            # Karatsuba 3-mul
            v0 = (a0 * b0) % p
            v1 = (a1 * b1) % p
            c0_k = (v0 - v1) % p
            c1_k = ((a0 + a1) * (b0 + b1) - v0 - v1) % p
            assert c0_k == c0_sb and c1_k == c1_sb
        print(f"{name}: FP2_KARATSUBA_MUL=100/100")
    print("PASS: R256_j0.1 Karatsuba 3-mul F_{p^2} identity verified on BLS12-381 and secp256k1.")

if __name__ == "__main__":
    main()
