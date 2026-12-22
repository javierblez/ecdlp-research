#!/usr/bin/env python3
"""Self-contained verifier for R270_j0.1: exact j=0 Weierstrass point tripling [3]P on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def ec_add(p1, p2, p):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def main():
    rng = random.Random(202604501)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        checked = 0
        while checked < 50:
            x = rng.randrange(1, p)
            rhs = (pow(x, 3, p) + b) % p
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = pow(rhs, (p + 1) // 4, p)
            P_pt = (x, y)
            P3 = ec_add(P_pt, ec_add(P_pt, P_pt, p), p)
            num = (pow(x, 9, p) - 96 * b * pow(x, 6, p) + 48 * b * b * pow(x, 3, p) + 64 * pow(b, 3, p)) % p
            den = (9 * x * x * pow(pow(x, 3, p) + 4 * b, 2, p)) % p
            assert (num * pow(den, -1, p)) % p == P3[0]
            checked += 1
        print(f"{name}: J0_TRIPLING_X_MATCH={checked}/50")
    print("PASS: R270_j0.1 exact j=0 Weierstrass point tripling verified on secp256k1 and BLS12-381.")

if __name__ == "__main__":
    main()
