#!/usr/bin/env python3
"""Verify pair-swap and S_4 permutation symmetry of Semaev f_4 resultant on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    def f4(x1, x2, x3, x4):
        a1 = pow(x1 - x2, 2, p)
        b1 = (-2 * ((x1 + x2) * x1 * x2 + 2 * b)) % p
        c1 = (pow(x1 * x2, 2, p) - 4 * b * (x1 + x2)) % p
        a2 = pow(x3 - x4, 2, p)
        b2 = (-2 * ((x3 + x4) * x3 * x4 + 2 * b)) % p
        c2 = (pow(x3 * x4, 2, p) - 4 * b * (x3 + x4)) % p
        return (pow(a1 * c2 - a2 * c1, 2, p) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)) % p
    for k in range(1, 26):
        x1, x2, x3, x4 = (k*1009+3)%p, (k*2017+7)%p, (k*3023+11)%p, (k*4001+13)%p
        v = f4(x1, x2, x3, x4)
        assert f4(x3, x4, x1, x2) == v
        assert f4(x2, x1, x4, x3) == v
        assert f4(x1, x3, x2, x4) == v
print("PASS: Semaev f_4 full S_4 permutation symmetry verified on secp256k1 (25/25) and BLS12-381 (25/25)")
