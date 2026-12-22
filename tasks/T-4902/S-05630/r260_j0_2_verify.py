#!/usr/bin/env python3
"""Self-contained verifier for R260_j0.2: 4-element Montgomery prefix-product backward sweep on secp256k1 & BLS12-381."""
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB

def main():
    rng = random.Random(202604402)
    for name, p in [("secp256k1", P_SECP), ("BLS12-381", P_BLS12)]:
        for _ in range(100):
            a, b, c, d = [rng.randrange(1, p) for _ in range(4)]
            p1 = a
            p2 = (p1 * b) % p
            p3 = (p2 * c) % p
            p4 = (p3 * d) % p
            u4 = pow(p4, -1, p)
            d_inv = (u4 * p3) % p
            u3 = (u4 * d) % p
            c_inv = (u3 * p2) % p
            u2 = (u3 * c) % p
            b_inv = (u2 * p1) % p
            a_inv = (u2 * b) % p
            assert (a * a_inv) % p == 1 and (b * b_inv) % p == 1 and (c * c_inv) % p == 1 and (d * d_inv) % p == 1
        print(f"{name}: BATCH_INV4_SWEEP=100/100")
    print("PASS: R260_j0.2 4-element Montgomery backward-sweep batch inversion verified.")

if __name__ == "__main__":
    main()
