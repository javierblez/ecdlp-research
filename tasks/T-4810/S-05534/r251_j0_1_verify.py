#!/usr/bin/env python3
"""Self-contained verifier for R251_j0.1: exact Semaev f_3 chord factorization on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def f3_j0(x1, x2, x3, b, p):
    return ((x1 - x2)**2 * x3**2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + (x1**2 * x2**2 - 4 * b * (x1 + x2))) % p

def main():
    rng = random.Random(20260431)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        pts = []
        while len(pts) < 40:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                pts.append((x, y))
        for i in range(0, 40, 2):
            x1, y1 = pts[i]
            x2, y2 = pts[i + 1]
            # Compute x3 for P1 + P2 and x3_diff for P1 - P2
            lam_add = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
            x3_add = (lam_add * lam_add - x1 - x2) % p
            lam_sub = ((-y2 - y1) * pow(x2 - x1, -1, p)) % p
            x3_sub = (lam_sub * lam_sub - x1 - x2) % p
            # f3 vanishes on BOTH P1+P2 and P1-P2!
            assert f3_j0(x1, x2, x3_add, b, p) == 0
            assert f3_j0(x1, x2, x3_sub, b, p) == 0
            # Exact factorization holds for arbitrary x3
            x3_rand = rng.randrange(1, p)
            lhs = (pow(x1 - x2, 2, p) * f3_j0(x1, x2, x3_rand, b, p)) % p
            t1 = (pow(x1 - x2, 2, p) * (x1 + x2 + x3_rand) - pow(y2 - y1, 2, p)) % p
            t2 = (pow(x1 - x2, 2, p) * (x1 + x2 + x3_rand) - pow(y2 + y1, 2, p)) % p
            assert lhs == (t1 * t2) % p
        print(f"{name}: SEMAEV_F3_CHORD_FACTOR=20/20")
    print("PASS: R251_j0.1 Semaev f_3 chord factorization verified on secp256k1 and BLS12-381.")

if __name__ == "__main__":
    main()
