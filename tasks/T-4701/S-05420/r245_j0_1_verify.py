#!/usr/bin/env python3
"""Self-contained verifier for R245_j0.1: exact Velu 3-isogeny y^2=x^3+b -> Y^2=X^3-27b."""
import random

# secp256k1 prime p = 2^256 - 2^32 - 977, b = 7
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B_SECP = 7

def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)

def sqrt_mod(a, p):
    assert p % 4 == 3
    r = pow(a % p, (p + 1) // 4, p)
    assert (r * r - a) % p == 0
    return r

def main():
    rng = random.Random(20260425)
    # 1. Exact check on 50 random points on secp256k1 (y^2 = x^3 + 7 mod P_SECP)
    checked_secp = 0
    while checked_secp < 50:
        x = rng.randrange(1, P_SECP)
        rhs = (pow(x, 3, P_SECP) + B_SECP) % P_SECP
        if legendre(rhs, P_SECP) != 1:
            continue
        y = sqrt_mod(rhs, P_SECP)
        assert (y * y - (pow(x, 3, P_SECP) + B_SECP)) % P_SECP == 0
        # Cleared-denominator check over Z (exact integers) and mod P_SECP
        xn = (pow(x, 3, P_SECP) + 4 * B_SECP) % P_SECP
        yn = (y * (pow(x, 3, P_SECP) - 8 * B_SECP)) % P_SECP
        lhs = (pow(yn, 2, P_SECP) - pow(xn, 3, P_SECP)) % P_SECP
        expected = (-27 * B_SECP * pow(x, 6, P_SECP)) % P_SECP
        assert lhs == expected
        # Affine 3-isogeny image (X, Y) lies on Y^2 = X^3 - 27*7
        X = (xn * pow(x, -2, P_SECP)) % P_SECP
        Y = (yn * pow(x, -3, P_SECP)) % P_SECP
        assert (Y * Y - (pow(X, 3, P_SECP) - 27 * B_SECP)) % P_SECP == 0
        checked_secp += 1

    # 2. Exact integer identity check (characteristic 0)
    for _ in range(30):
        x = rng.randrange(-1000, 1000)
        y = rng.randrange(-1000, 1000)
        b = y * y - x ** 3
        lhs = (y * (x ** 3 - 8 * b)) ** 2 - (x ** 3 + 4 * b) ** 3
        assert lhs == -27 * b * (x ** 6)

    print(f"SECP256K1_3ISOG_POINTS={checked_secp}/50 CHAR0_CHECKS=30/30")
    print("PASS: R245_j0.1 Velu 3-isogeny curve equation verified.")

if __name__ == "__main__":
    main()
