#!/usr/bin/env python3
"""Verify exact BLS12 subgroup-order divisibility 3*(p+1-(x+1)) == (x-1)^2*(x^4-x^2+1) on BLS12-381 & BLS12-377."""
curves = [
    ("BLS12-381", -0xd201000000010000,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
    ("BLS12-377", 0x8508c00000000001,
     0x01ae3a4617c510eac63b05c06ca1493b1a22d9f300f5138f1ef3622fba094800170b5d44300000008508c00000000001,
     0x12ab655e9a2ca55660b44d1e5c37b00159aa76fed00000010a11800000000001),
]
for name, x, p, r in curves:
    assert r == x ** 4 - x * x + 1
    assert 3 * p == (x - 1) ** 2 * r + 3 * x
    assert 3 * (p + 1 - (x + 1)) == (x - 1) ** 2 * r
    assert (x - 1) ** 2 % 3 == 0
    cof = ((x - 1) ** 2) // 3
    assert p + 1 - (x + 1) == cof * r
print("PASS: Exact BLS12 subgroup-order & cofactor factorization verified on BLS12-381 and BLS12-377")
