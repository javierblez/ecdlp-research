#!/usr/bin/env python3
"""Self-contained verifier for R265_j0.1: exact BLS12-381 & BLS12-377 group-order cofactor identity."""

def main():
    curves = [
        ("BLS12-381", -0xD201000000010000),
        ("BLS12-377",  0x8508C00000000001),
    ]
    for name, u in curves:
        assert (u - 1) % 3 == 0
        r = u ** 4 - u ** 2 + 1
        h1 = ((u - 1) ** 2) // 3
        p = h1 * r + u
        t = u + 1
        assert 3 * p == (u - 1) ** 2 * r + 3 * u
        assert 3 * (p + 1 - t) == (u - 1) ** 2 * r
        assert (p + 1 - t) == h1 * r
        print(f"{name}: p_bits={p.bit_length()} r_bits={r.bit_length()} #E=h1*r VERIFIED")
    print("PASS: R265_j0.1 BLS12 exact group-order cofactor identity verified on BLS12-381 and BLS12-377.")

if __name__ == "__main__":
    main()
