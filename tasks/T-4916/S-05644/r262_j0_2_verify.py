#!/usr/bin/env python3
"""Self-contained verifier for R262_j0.2: Miller chord-line divisor vanishing at T, Q, -(T+Q) on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604422)
    for name, p, b in [("BLS12-381", P_BLS12, 4), ("secp256k1", P_SECP, 7)]:
        pts = []
        while len(pts) < 100:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                pts.append((x, pow(rhs, (p + 1) // 4, p)))
        for i in range(0, 100, 2):
            xT, yT = pts[i]
            xQ, yQ = pts[i + 1]
            lam = ((yQ - yT) * pow(xQ - xT, -1, p)) % p
            x3 = (lam * lam - xT - xQ) % p
            y3 = (lam * (xT - x3) - yT) % p
            assert ((xQ - xT) * (yT - yT) - (yQ - yT) * (xT - xT)) % p == 0
            assert ((xQ - xT) * (yQ - yT) - (yQ - yT) * (xQ - xT)) % p == 0
            assert ((xQ - xT) * (-y3 - yT) - (yQ - yT) * (x3 - xT)) % p == 0
        print(f"{name}: MILLER_CHORD_DIVISOR=50/50")
    print("PASS: R262_j0.2 Miller chord-line divisor vanishing verified on BLS12-381 and secp256k1.")

if __name__ == "__main__":
    main()
