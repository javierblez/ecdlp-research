#!/usr/bin/env python3
"""Self-contained verifier for R264_j0.3: Fouque-Tibouchi exact square cancellation identity on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604443)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        s = pow((-3) % p, (p + 1) // 4, p)
        assert (s * s + 3) % p == 0
        for _ in range(100):
            t = rng.randrange(1, p)
            den = (1 + b + t * t) % p
            if den == 0: continue
            w = (s * t * pow(den, -1, p)) % p
            z = (s - 2 * w * t) % p
            assert (1 - z * z) % p == (4 * (1 + w * w * (1 + b))) % p
            lhs = (pow(1 - z * z, 3, p) - 16 * b * (1 + 3 * z * z) + 64 * b * b) % p
            rhs = (64 * pow(1 + b, 2, p) * (pow(w * w + 1, 3, p) + b * pow(w, 6, p))) % p
            assert lhs == rhs
        print(f"{name}: SVDW_EXACT_SQUARE_ID=100/100")
    print("PASS: R264_j0.3 Fouque-Tibouchi exact square cancellation identity verified.")

if __name__ == "__main__":
    main()
