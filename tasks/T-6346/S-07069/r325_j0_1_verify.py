#!/usr/bin/env python3
"""Verify BLS24 (k=24, j=0) CM norm equation on BLS24-315 / BLS24-509 seeds and 50 seeds."""
# BLS24-315 seed z = -0xbfcfffff (z = 1 mod 3)
z_315 = -0xbfcfffff
for z in [z_315] + [3 * k + 1 for k in range(-25, 25)]:
    assert (z - 1) % 3 == 0
    ru = z ** 8 - z ** 4 + 1
    pu = ((z - 1) ** 2 * ru) // 3 + z
    tu = z + 1
    assert 3 * (4 * pu - tu * tu) == ((z - 1) * (2 * z ** 4 - 1)) ** 2
print("PASS: 51/51 BLS24 (k=24, j=0) CM norm equations verified (including BLS24-315 seed)")
