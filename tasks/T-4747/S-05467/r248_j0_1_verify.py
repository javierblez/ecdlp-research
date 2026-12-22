#!/usr/bin/env python3
"""Self-contained verifier for R248_j0.1: Renes-Costello-Batina complete projective doubling on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(20260428)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        checked = 0
        while checked < 40:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = pow(rhs, (p + 1) // 4, p)
            Z = rng.randrange(1, p)
            X = (x * Z) % p
            Y = (y * Z) % p
            assert (Y * Y * Z - (pow(X, 3, p) + b * pow(Z, 3, p))) % p == 0
            X3 = (2 * X * Y * (Y * Y - 9 * b * Z * Z)) % p
            Y3 = (pow(Y, 4, p) + 18 * b * Y * Y * Z * Z - 27 * b * b * pow(Z, 4, p)) % p
            Z3 = (8 * pow(Y, 3, p) * Z) % p
            assert (Y3 * Y3 * Z3 - (pow(X3, 3, p) + b * pow(Z3, 3, p))) % p == 0
            # Verify affine match with standard chord-tangent doubling
            lam = (3 * x * x * pow(2 * y, -1, p)) % p
            x2 = (lam * lam - 2 * x) % p
            y2 = (lam * (x - x2) - y) % p
            invZ3 = pow(Z3, -1, p)
            assert (X3 * invZ3) % p == x2 and (Y3 * invZ3) % p == y2
            checked += 1
        print(f"{name}: RCB_PROJ_DOUBLING_VERIFIED={checked}/40")
    print("PASS: R248_j0.1 Renes-Costello-Batina complete j=0 projective doubling verified.")

if __name__ == "__main__":
    main()
