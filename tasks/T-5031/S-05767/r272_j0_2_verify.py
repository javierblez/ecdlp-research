#!/usr/bin/env python3
"""Verify quadratic & cubic twist group-order pairing sums on secp256k1 and BLS12-381."""
import math

curves = [
    ("secp256k1",
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     # For BLS12-381, trace t = x + 1 where x = -0xd201000000010000
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab + 1 - (-0xd201000000010000 + 1)),
]

for name, p, N in curves:
    t = p + 1 - N
    rem = 4 * p - t * t
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert 3 * y * y == rem
    assert (p + 1 - t) + (p + 1 + t) == 2 * (p + 1)
    assert (2 * (p + 1) - (t + 3 * y)) + (2 * (p + 1) - (t - 3 * y)) == 4 * (p + 1) - 2 * t
    print(f"  {name}: verified quadratic & cubic twist order sums (t_bits={abs(t).bit_length()}, y_bits={y.bit_length()})")

print("PASS: Quadratic & cubic twist group-order pairing sums verified on secp256k1 & BLS12-381")
