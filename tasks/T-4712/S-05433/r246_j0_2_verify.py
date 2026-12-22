#!/usr/bin/env python3
"""Self-contained verifier for R246_j0.2: non-residue negation square-root witness on secp256k1 and BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604262)
    for name, p in [("secp256k1", P_SECP), ("BLS12-381", P_BLS12)]:
        k = (p - 3) // 4
        nqr_checked = 0
        while nqr_checked < 40:
            a = rng.randrange(1, p)
            if pow(a, 2 * k + 1, p) == p - 1:
                neg_a = (-a) % p
                assert pow(neg_a, 2 * k + 1, p) == 1
                r = pow(neg_a, k + 1, p)
                assert pow(r, 2, p) == neg_a
                nqr_checked += 1
        print(f"{name}: NQR_NEG_SQRT={nqr_checked}/40")
    print("PASS: R246_j0.2 non-residue negation square-root witness verified.")

if __name__ == "__main__":
    main()
