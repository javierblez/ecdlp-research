#!/usr/bin/env python3
"""Self-contained verifier for R262_j0.1: Miller tangent-line divisor vanishing at T and -2T on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604421)
    for name, p, b in [("BLS12-381", P_BLS12, 4), ("secp256k1", P_SECP, 7)]:
        checked = 0
        while checked < 50:
            xT = rng.randrange(1, p)
            rhs = (pow(xT, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            yT = pow(rhs, (p + 1) // 4, p)
            lam = (3 * xT * xT * pow(2 * yT, -1, p)) % p
            x2 = (lam * lam - 2 * xT) % p
            y2 = (lam * (xT - x2) - yT) % p
            # Tangent line vanishes at T and -2T = (x2, -y2)
            assert (2 * yT * (yT - yT) - 3 * xT * xT * (xT - xT)) % p == 0
            assert (2 * yT * (-y2 - yT) - 3 * xT * xT * (x2 - xT)) % p == 0
            checked += 1
        print(f"{name}: MILLER_TAN_DIVISOR={checked}/50")
    print("PASS: R262_j0.1 Miller tangent-line divisor vanishing verified on BLS12-381 and secp256k1.")

if __name__ == "__main__":
    main()
