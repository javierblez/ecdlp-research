#!/usr/bin/env python3
"""Self-contained verifier for R256_j0.3: norm-conjugate inversion in F_{p^2} on BLS12-381 & secp256k1."""
import random

P_BLS12 = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def main():
    rng = random.Random(202604363)
    for name, p in [("BLS12-381", P_BLS12), ("secp256k1", P_SECP)]:
        for _ in range(100):
            a0, a1 = rng.randrange(1, p), rng.randrange(1, p)
            norm = (a0 * a0 + a1 * a1) % p
            n_inv = pow(norm, -1, p)
            b0 = (a0 * n_inv) % p
            b1 = (-a1 * n_inv) % p
            re = (a0 * b0 - a1 * b1) % p
            im = (a0 * b1 + a1 * b0) % p
            assert re == 1 and im == 0
        print(f"{name}: FP2_NORM_CONJ_INV=100/100")
    print("PASS: R256_j0.3 norm-conjugate inversion in F_{p^2} verified.")

if __name__ == "__main__":
    main()
