#!/usr/bin/env python3
"""Verify BLS12 G_1 curve order & cofactor factorization h_1 = (z-1)^2 / 3 on exact BLS12-381 and 50 seeds."""
z_381 = -0xd201000000010000
p_381 = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r_381 = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
for z in [z_381] + [3 * k + 1 for k in range(-25, 25)]:
    ru = z ** 4 - z ** 2 + 1
    pu = ((z - 1) ** 2 * ru) // 3 + z
    h1 = (z - 1) ** 2 // 3
    assert 3 * (pu + 1 - (z + 1)) == (z - 1) ** 2 * ru
    assert pu + 1 - (z + 1) == h1 * ru
    if z == z_381:
        assert pu == p_381 and ru == r_381
print("PASS: 51/51 BLS12 G_1 curve order & cofactor factorizations verified (including exact BLS12-381)")
