#!/usr/bin/env python3
"""Self-contained verifier for R252_j0.1: j=0 doubling abscissa numerator phi_2(x) = x^4 - 8bx on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604321)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        checked = 0
        while checked < 50:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = pow(rhs, (p + 1) // 4, p)
            phi2 = (pow(x, 4, p) - 8 * b * x) % p
            psi2_sq = (4 * y * y) % p
            lhs = (pow(3 * x * x, 2, p) - 2 * x * psi2_sq) % p
            assert lhs == phi2
            # Match affine doubling x(2P) = lam^2 - 2x
            lam = (3 * x * x * pow(2 * y, -1, p)) % p
            x2 = (lam * lam - 2 * x) % p
            assert x2 == (phi2 * pow(psi2_sq, -1, p)) % p
            checked += 1
        print(f"{name}: PHI2_DOUBLING_VERIFIED={checked}/50")
    print("PASS: R252_j0.1 j=0 doubling abscissa numerator phi_2 verified.")

if __name__ == "__main__":
    main()
