#!/usr/bin/env python3
"""Verify BLS12 j=0 CM norm equation 3*(4*p - t^2) = ((z - 1)*(2*z^2 - 1))^2 on exact BLS12-381 and 50 seeds."""
z_381 = -0xd201000000010000
p_381 = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
for z in [z_381] + [3 * k + 1 for k in range(-25, 25)]:
    assert (z - 1) % 3 == 0
    pu = ((z - 1) ** 2 * (z ** 4 - z ** 2 + 1)) // 3 + z
    tu = z + 1
    assert 3 * (4 * pu - tu * tu) == ((z - 1) * (2 * z * z - 1)) ** 2
    if z == z_381:
        assert pu == p_381
print("PASS: 51/51 BLS12 CM norm equations verified (including exact BLS12-381 prime)")
