#!/usr/bin/env python3
"""Verify BLS24 G_1 curve order & cofactor factorization h_1 = (z-1)^2 / 3 on BLS24-315 and 50 seeds."""
z_315 = -0xbfcfffff
for z in [z_315] + [3 * k + 1 for k in range(-25, 25)]:
    ru = z ** 8 - z ** 4 + 1
    pu = ((z - 1) ** 2 * ru) // 3 + z
    h1 = (z - 1) ** 2 // 3
    assert 3 * (pu + 1 - (z + 1)) == (z - 1) ** 2 * ru
    assert pu + 1 - (z + 1) == h1 * ru
print("PASS: 51/51 BLS24 G_1 curve order & cofactor factorizations verified (including BLS24-315)")
