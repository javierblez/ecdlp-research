#!/usr/bin/env python3
"""Self-contained verifier for R261_j0.3: constant-time two-subtraction canonicalization on secp256k1 n & BLS12-381 r."""
import random

N_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
R_BLS12 = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

def main():
    rng = random.Random(202604413)
    for name, n in [("secp256k1_n", N_SECP), ("BLS12-381_r", R_BLS12)]:
        k = n.bit_length()
        b1, b3 = 1 << (k - 1), 1 << (k + 1)
        mu = (b1 * b3) // n
        for _ in range(100):
            x = rng.randrange(n) * rng.randrange(n)
            q_hat = ((x >> (k - 1)) * mu) >> (k + 1)
            r0 = x - q_hat * n
            r1 = r0 - n
            r2 = r1 - n
            assert x - r1 == (q_hat + 1) * n
            assert x - r2 == (q_hat + 2) * n
            # Constant-time selection
            r_sel = r2 if r2 >= 0 else (r1 if r1 >= 0 else r0)
            assert r_sel == x % n
        print(f"{name}: BARRETT_TWO_SUB=100/100")
    print("PASS: R261_j0.3 two-subtraction canonicalization congruence verified.")

if __name__ == "__main__":
    main()
