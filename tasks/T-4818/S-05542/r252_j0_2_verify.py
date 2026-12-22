#!/usr/bin/env python3
"""Self-contained verifier for R252_j0.2: 4-division polynomial factor psi_4/(4y) = x^6 + 20bx^3 - 8b^2 on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604322)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        checked = 0
        while checked < 50:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = pow(rhs, (p + 1) // 4, p)
            phi2 = (pow(x, 4, p) - 8 * b * x) % p
            lhs = (3 * x * x * (4 * x * y * y - phi2) - 8 * pow(y, 4, p)) % p
            psi4_fac = (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p
            assert lhs == psi4_fac
            # Match affine doubling ordinate y(2P) = psi4_fac / (8*y^3)
            lam = (3 * x * x * pow(2 * y, -1, p)) % p
            x2 = (lam * lam - 2 * x) % p
            y2 = (lam * (x - x2) - y) % p
            assert y2 == (psi4_fac * pow(8 * pow(y, 3, p), -1, p)) % p
            checked += 1
        print(f"{name}: PSI4_DOUBLING_Y_VERIFIED={checked}/50")
    print("PASS: R252_j0.2 4-division polynomial factor psi_4/(4y) verified.")

if __name__ == "__main__":
    main()
