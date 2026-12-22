#!/usr/bin/env python3
"""Self-contained verifier for R257_j0.1: twisted Fermat-Hessian cubic to j=0 Weierstrass map on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604371)
    for name, p in [("secp256k1", P_SECP), ("BLS12-381", P_BLS12)]:
        checked = 0
        for _ in range(50):
            d = rng.randrange(1, p)
            b = (-432 * d * d) % p
            # Pick a random point on y^2 = x^3 + b, map to Hessian, then map back!
            while True:
                x = rng.randrange(1, p)
                rhs = (pow(x, 3, p) + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    y = pow(rhs, (p + 1) // 4, p)
                    break
            X = (36 * d + y) % p
            Y = (36 * d - y) % p
            Z = (-6 * x) % p
            assert (pow(X, 3, p) + pow(Y, 3, p) + d * pow(Z, 3, p)) % p == 0
            u = (X + Y) % p
            v = (X - Y) % p
            assert (pow(36 * d * v, 2, p) * u - (pow(-12 * d * Z, 3, p) - 432 * d * d * pow(u, 3, p))) % p == 0
            x_back = (-12 * d * Z * pow(u, -1, p)) % p
            y_back = (36 * d * v * pow(u, -1, p)) % p
            assert x_back == x and y_back == y
            checked += 1
        print(f"{name}: HESSIAN_WEIERSTRASS_BIRATIONAL={checked}/50")
    print("PASS: R257_j0.1 twisted Fermat-Hessian to j=0 Weierstrass birational map verified.")

if __name__ == "__main__":
    main()
