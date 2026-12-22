#!/usr/bin/env python3
"""Verify Frobenius characteristic polynomial X^2 - t*X + p vanishes at eigenvalues 1 (G_1) and p (G_2) mod r on BN254 & BLS12-381."""
curves = [
    ("BN254",
     0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47,
     0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001,
     6 * 4965661367192848881**2 + 1),
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     -0xd201000000010000 + 1),
]
for name, p, r, t in curves:
    assert (p + 1 - t) % r == 0
    assert (1 - t + p) % r == 0
    assert (p * p - t * p + p) % r == 0
    assert (p - 1) % r != 0  # ensures G_1 and G_2 eigenspaces are distinct!
print("PASS: Frobenius G_1 (1) & G_2 (p) eigenvalue characteristic polynomial verified on BN254 and BLS12-381")
