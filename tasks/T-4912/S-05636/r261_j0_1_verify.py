#!/usr/bin/env python3
"""Self-contained verifier for R261_j0.1: Barrett reduction on secp256k1 scalar order n & BLS12-381 scalar order r."""
import random

N_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
R_BLS12 = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

def main():
    rng = random.Random(202604411)
    for name, n in [("secp256k1_n", N_SECP), ("BLS12-381_r", R_BLS12)]:
        k = n.bit_length()
        b1 = 1 << (k - 1)
        b3 = 1 << (k + 1)
        b2 = b1 * b3  # 2^(2k)
        mu = b2 // n
        max_subs = 0
        for _ in range(100):
            a = rng.randrange(n)
            b = rng.randrange(n)
            x = a * b
            q_hi = x >> (k - 1)
            q_hat = (q_hi * mu) >> (k + 1)
            r = x - q_hat * n
            q_true, rem = divmod(x, n)
            assert x - r == q_hat * n
            assert r - rem == (q_true - q_hat) * n
            assert 0 <= r < 3 * n
            subs = 0
            while r >= n:
                r -= n
                subs += 1
            assert subs <= 2 and r == rem
            max_subs = max(max_subs, subs)
        print(f"{name}: BARRETT_REDC=100/100 MAX_SUBS={max_subs} (<= 2)")
    print("PASS: R261_j0.1 Barrett reduction verified on secp256k1 and BLS12-381 scalar orders.")

if __name__ == "__main__":
    main()
