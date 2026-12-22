#!/usr/bin/env python3
"""Self-contained verifier for R255_j0.1: exact Montgomery REDC on BLS12-381 (381-bit prime, R = 2^384)."""
import random

# BLS12-381 base field prime p (381 bits) and Montgomery radix R = 2^384 (6 x 64-bit limbs)
P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R_BASE = 1 << 384

def main():
    R_inv = pow(R_BASE, -1, P)
    n_prime = (-pow(P, -1, R_BASE)) % R_BASE
    assert (R_BASE * R_inv - P * n_prime) % R_BASE == 1 % R_BASE
    # Compute exact integer Bezout R_inv_exact so R_BASE * R_inv_exact - P * n_prime == 1
    assert (1 + P * n_prime) % R_BASE == 0
    R_inv_exact = (1 + P * n_prime) // R_BASE
    assert R_BASE * R_inv_exact - P * n_prime == 1
    assert R_inv_exact % P == R_inv

    rng = random.Random(202604351)
    for _ in range(100):
        a = rng.randrange(P)
        b = rng.randrange(P)
        T = a * b
        m = (T * n_prime) & (R_BASE - 1)
        q = (T * n_prime - m) // R_BASE
        assert m == T * n_prime - q * R_BASE
        assert T + m * P == R_BASE * (T * R_inv_exact - q * P)
        t = (T + m * P) >> 384
        if t >= P:
            t -= P
        assert t == (T * R_inv) % P
    print("BLS12_381_MONTGOMERY_REDC=100/100")
    print("PASS: R255_j0.1 Montgomery REDC divisibility & congruence verified on BLS12-381 (R=2^384).")

if __name__ == "__main__":
    main()
