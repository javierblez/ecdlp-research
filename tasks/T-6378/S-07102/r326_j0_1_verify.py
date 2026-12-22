#!/usr/bin/env python3
"""Verify BLS48 (k=48, j=0) CM norm equation on 32-bit BLS48 seed and 50 seeds (z = 1 mod 3)."""
z_seed = -0xfffc003e
for z in [z_seed] + [3 * k + 1 for k in range(-25, 25)]:
    assert (z - 1) % 3 == 0
    ru = z ** 16 - z ** 8 + 1
    pu = ((z - 1) ** 2 * ru) // 3 + z
    tu = z + 1
    assert 3 * (4 * pu - tu * tu) == ((z - 1) * (2 * z ** 8 - 1)) ** 2
print("PASS: 51/51 BLS48 (k=48, j=0) CM norm equations verified")
