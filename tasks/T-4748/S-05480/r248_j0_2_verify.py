#!/usr/bin/env python3
"""Self-contained verifier for R248_j0.2: branchless point-at-infinity preservation for RCB j=0 doubling."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604282)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        for _ in range(50):
            X, Y, Z = 0, rng.randrange(1, p), 0
            X3 = (2 * X * Y * (Y * Y - 9 * b * Z * Z)) % p
            Y3 = (pow(Y, 4, p) + 18 * b * Y * Y * Z * Z - 27 * b * b * pow(Z, 4, p)) % p
            Z3 = (8 * pow(Y, 3, p) * Z) % p
            assert X3 == 0 and Y3 == pow(Y, 4, p) and Y3 != 0 and Z3 == 0
        print(f"{name}: RCB_INFINITY_PRESERVED=50/50")
    print("PASS: R248_j0.2 branchless point-at-infinity preservation verified.")

if __name__ == "__main__":
    main()
