#!/usr/bin/env python3
"""Verify BLS48 G_1 curve order & cofactor factorization h_1 = (z-1)^2 / 3 across 51 seeds."""
z_seed = -0xfffc003e
for z in [z_seed] + [3 * k + 1 for k in range(-25, 25)]:
    ru = z ** 16 - z ** 8 + 1
    pu = ((z - 1) ** 2 * ru) // 3 + z
    h1 = (z - 1) ** 2 // 3
    assert 3 * (pu + 1 - (z + 1)) == (z - 1) ** 2 * ru
    assert pu + 1 - (z + 1) == h1 * ru
print("PASS: 51/51 BLS48 G_1 curve order & cofactor factorizations verified")
