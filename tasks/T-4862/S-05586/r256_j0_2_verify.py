#!/usr/bin/env python3
"""Self-contained verifier for R256_j0.2: complex 2-mul squaring in F_{p^2} on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604362)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        for _ in range(100):
            a0, a1 = rng.randrange(p), rng.randrange(p)
            c0_sb = (a0 * a0 - a1 * a1) % p
            c1_sb = (2 * a0 * a1) % p
            c0_cx = ((a0 + a1) * (a0 - a1)) % p
            c1_cx = (2 * a0 * a1) % p
            assert c0_cx == c0_sb and c1_cx == c1_sb
        print(f"{name}: FP2_COMPLEX_SQ=100/100")
    print("PASS: R256_j0.2 complex 2-mul squaring in F_{p^2} verified.")

if __name__ == "__main__":
    main()
