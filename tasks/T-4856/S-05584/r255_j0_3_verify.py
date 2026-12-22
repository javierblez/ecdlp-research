#!/usr/bin/env python3
"""Self-contained verifier for R255_j0.3: Montgomery domain conversion round-trip on BLS12-381 (R = 2^384)."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R_BASE = 1 << 384

def main():
    R_inv = pow(R_BASE, -1, P)
    s = (R_BASE * R_inv - 1) // P
    assert R_BASE * R_inv == 1 + s * P
    n_prime = (-pow(P, -1, R_BASE)) % R_BASE
    R2_mod_p = (R_BASE * R_BASE) % P

    def redc(T):
        m = (T * n_prime) & (R_BASE - 1)
        t = (T + m * P) >> 384
        return t - P if t >= P else t

    rng = random.Random(202604353)
    for _ in range(100):
        a = rng.randrange(P)
        a_bar = redc(a * R2_mod_p)
        assert a_bar == (a * R_BASE) % P
        c1 = (a_bar - a * R_BASE) // P
        assert a_bar == a * R_BASE + c1 * P
        assert a_bar * R_inv - a == (a * s + c1 * R_inv) * P
        a_back = redc(a_bar)
        assert a_back == a
    print("BLS12_381_MON_ROUNDTRIP=100/100")
    print("PASS: R255_j0.3 Montgomery domain conversion round-trip verified on BLS12-381.")

if __name__ == "__main__":
    main()
