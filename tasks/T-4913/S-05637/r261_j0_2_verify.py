#!/usr/bin/env python3
"""Self-contained verifier for R261_j0.2: exact Barrett reciprocal error decomposition on secp256k1 n & BLS12-381 r."""
import random

N_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
R_BLS12 = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

def main():
    rng = random.Random(202604412)
    for name, n in [("secp256k1_n", N_SECP), ("BLS12-381_r", R_BLS12)]:
        k = n.bit_length()
        b1 = 1 << (k - 1)
        b3 = 1 << (k + 1)
        b2 = b1 * b3
        mu, eps = divmod(b2, n)
        assert b2 == mu * n + eps and 0 <= eps < n
        for _ in range(100):
            x = rng.randrange(n) * rng.randrange(n)
            q_hi, x_lo = divmod(x, b1)
            q_hat, rem_q = divmod(q_hi * mu, b3)
            lhs = b2 * (x - q_hat * n)
            rhs = b2 * x_lo + q_hi * b1 * eps + b1 * rem_q * n
            assert lhs == rhs
            assert 0 <= x - q_hat * n < 3 * n
        print(f"{name}: BARRETT_ERROR_DECOMP=100/100")
    print("PASS: R261_j0.2 exact Barrett reciprocal error decomposition verified.")

if __name__ == "__main__":
    main()
