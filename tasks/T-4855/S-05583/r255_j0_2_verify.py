#!/usr/bin/env python3
"""Self-contained verifier for R255_j0.2: Montgomery multiplication domain closure on BLS12-381 (R = 2^384)."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R_BASE = 1 << 384

def main():
    n_prime = (-pow(P, -1, R_BASE)) % R_BASE
    rng = random.Random(202604352)
    for _ in range(100):
        a = rng.randrange(P)
        b = rng.randrange(P)
        a_bar = (a * R_BASE) % P
        b_bar = (b * R_BASE) % P
        k1 = (a * R_BASE - a_bar) // P
        k2 = (b * R_BASE - b_bar) // P
        assert a_bar == a * R_BASE - k1 * P
        assert b_bar == b * R_BASE - k2 * P
        T = a_bar * b_bar
        m = (T * n_prime) & (R_BASE - 1)
        res = (T + m * P) >> 384
        assert res * R_BASE == a_bar * b_bar + m * P
        assert res * R_BASE - (a * b * R_BASE) * R_BASE == (m - k1 * b_bar - k2 * a * R_BASE) * P
        assert res % P == (a * b * R_BASE) % P
    print("BLS12_381_MONMUL_CLOSURE=100/100")
    print("PASS: R255_j0.2 Montgomery multiplication domain closure verified on BLS12-381.")

if __name__ == "__main__":
    main()
