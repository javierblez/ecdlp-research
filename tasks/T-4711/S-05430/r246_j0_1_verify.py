#!/usr/bin/env python3
"""Self-contained verifier for R246_j0.1: direct sqrt formula (a^(k+1))^2 = a for p = 4k+3 (secp256k1 & BLS12-381)."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(20260426)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        assert p % 4 == 3
        k = (p - 3) // 4
        assert 4 * k + 3 == p
        qr_checked = 0
        while qr_checked < 40:
            x = rng.randrange(1, p)
            a = (pow(x, 3, p) + b) % p
            if a == 0:
                continue
            if pow(a, 2 * k + 1, p) == 1:
                y = pow(a, k + 1, p)
                assert pow(y, 2, p) == a
                qr_checked += 1
        print(f"{name}: QR_SQRT_VERIFIED={qr_checked}/40")
    print("PASS: R246_j0.1 direct p=4k+3 square-root decompression verified on secp256k1 and BLS12-381.")

if __name__ == "__main__":
    main()
