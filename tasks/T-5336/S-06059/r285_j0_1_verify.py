#!/usr/bin/env python3
"""Verify Phi_6 and Phi_12 cyclotomic factorizations on BLS12-381, BN254, and BLS12-377 seeds."""
seeds = [
    ("BLS12-381", -0xd201000000010000),
    ("BLS12-377", 0x8508c00000000001),
    ("BN254", 4965661367192848881),
]
for name, x in seeds:
    assert x ** 6 - 1 == (x - 1) * (x + 1) * (x * x + x + 1) * (x * x - x + 1)
    assert x ** 12 - 1 == (x ** 6 - 1) * (x * x + 1) * (x ** 4 - x * x + 1)
print(f"PASS: Exact Phi_6 & Phi_12 cyclotomic factorizations verified on {len(seeds)}/{len(seeds)} pairing-friendly seeds")
