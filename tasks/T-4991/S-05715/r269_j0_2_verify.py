#!/usr/bin/env python3
"""Self-contained verifier for R269_j0.2: Chebyshev-Lucas cyclotomic cubing in G_{Phi_6} on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def cayley_unit(rng, p):
    while True:
        t = rng.randrange(1, p)
        den = (1 + t * t) % p
        if den != 0:
            inv = pow(den, -1, p)
            return ((1 - t * t) * inv) % p, (2 * t * inv) % p

def main():
    rng = random.Random(202604492)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        v = p - 1  # w^2 = -1
        for _ in range(100):
            a, b = cayley_unit(rng, p)
            # Full (a + b*w)^3 in F_p[w]/(w^2 - v)
            a2 = (a * a + v * b * b) % p
            b2 = (2 * a * b) % p
            a3_full = (a2 * a + v * b2 * b) % p
            b3_full = (a2 * b + b2 * a) % p
            # Chebyshev-Lucas formula
            a3_ch = (4 * pow(a, 3, p) - 3 * a) % p
            b3_ch = ((4 * a * a - 1) * b) % p
            assert a3_full == a3_ch and b3_full == b3_ch
        print(f"{name}: CHEBYSHEV_CYCLOTOMIC_CUBE=100/100")
    print("PASS: R269_j0.2 Chebyshev-Lucas cyclotomic cubing verified.")

if __name__ == "__main__":
    main()
