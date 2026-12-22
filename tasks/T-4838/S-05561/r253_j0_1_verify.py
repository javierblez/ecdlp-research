#!/usr/bin/env python3
"""Self-contained verifier for R253_j0.1: Jacobian-Affine mixed addition X-coordinate match on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604331)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        pts = []
        while len(pts) < 60:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                pts.append((x, y))
        for i in range(0, 60, 2):
            x1, y1 = pts[i]
            x2, y2 = pts[i + 1]
            Z1 = rng.randrange(1, p)
            X1 = (x1 * Z1 * Z1) % p
            Y1 = (y1 * pow(Z1, 3, p)) % p
            H = (x2 * Z1 * Z1 - X1) % p
            Rc = (y2 * pow(Z1, 3, p) - Y1) % p
            X3 = (Rc * Rc - pow(H, 3, p) - 2 * X1 * H * H) % p
            Z3 = (Z1 * H) % p
            assert X3 == (pow(Z1, 6, p) * ((y2 - y1)**2 - (x2 - x1)**2 * (x1 + x2))) % p
            assert (Z3 * Z3) % p == (pow(Z1, 6, p) * (x2 - x1)**2) % p
            # Affine match
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
            x3_aff = (lam * lam - x1 - x2) % p
            assert (X3 * pow(Z3 * Z3, -1, p)) % p == x3_aff
        print(f"{name}: JACOBIAN_MIXED_X=30/30")
    print("PASS: R253_j0.1 Jacobian-Affine mixed addition X-coordinate equivalence verified.")

if __name__ == "__main__":
    main()
