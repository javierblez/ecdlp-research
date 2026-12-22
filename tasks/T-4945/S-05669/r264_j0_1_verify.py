#!/usr/bin/env python3
"""Self-contained verifier for R264_j0.1: Fouque-Tibouchi / SVDW hash-to-curve on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604441)
    for name, p, b in [("secp256k1", P_SECP, 7), ("BLS12-381", P_BLS12, 4)]:
        s = pow((-3) % p, (p + 1) // 4, p)
        assert (s * s + 3) % p == 0
        inv2 = pow(2, -1, p)
        mapped = 0
        for _ in range(50):
            t = rng.randrange(1, p)
            den = (1 + b + t * t) % p
            if den == 0:
                continue
            w = (s * t * pow(den, -1, p)) % p
            x1 = (((-1 + s) * inv2) - w * t) % p
            x2 = (-1 - x1) % p
            x3 = (1 + pow(w * w, -1, p)) % p
            z = (x1 - x2) % p
            assert (4 * x1 * x2) % p == (1 - z * z) % p
            assert (4 * (pow(x1, 3, p) + pow(x2, 3, p))) % p == (-1 - 3 * z * z) % p
            # Guaranteed valid curve point among {x1, x2, x3}
            found = False
            for x in (x1, x2, x3):
                rhs = (pow(x, 3, p) + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    y = pow(rhs, (p + 1) // 4, p)
                    assert (y * y - rhs) % p == 0
                    found = True
                    break
            assert found, "SVDW must always yield at least one valid curve point"
            mapped += 1
        print(f"{name}: SVDW_HASH_TO_CURVE={mapped}/50")
    print("PASS: R264_j0.1 Fouque-Tibouchi / SVDW pair identities and hash-to-curve verified.")

if __name__ == "__main__":
    main()
