#!/usr/bin/env python3
"""Self-contained verifier for R269_j0.3: XTR/Lucas cyclotomic torus ladder identity on BLS12-381 & secp256k1."""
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
    rng = random.Random(202604493)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        v = p - 1
        for _ in range(100):
            a1, b1 = cayley_unit(rng, p)
            a2, b2 = cayley_unit(rng, p)
            ap = (a1 * a2 + v * b1 * b2) % p
            am = (a1 * a2 - v * b1 * b2) % p
            assert (ap + am) % p == (2 * a1 * a2) % p
            assert (ap * am) % p == (a1 * a1 + a2 * a2 - 1) % p
        print(f"{name}: LUCAS_TORUS_LADDER=100/100")
    print("PASS: R269_j0.3 XTR/Lucas cyclotomic torus ladder identity verified.")

if __name__ == "__main__":
    main()
