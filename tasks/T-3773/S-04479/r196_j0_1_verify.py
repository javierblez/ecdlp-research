#!/usr/bin/env python3
"""Self-contained verifier for R196_j0.1: verifies exact final-exponentiation
cyclotomic splitting (p^12 - 1) = (p^6 - 1)*(p^2 + 1)*(p^4 - p^2 + 1) and
r | Phi_12(p) on both BN254 and BLS12-381."""

curves = [
    ("BN254",
     0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47,
     0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001),
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
]
for name, p, r in curves:
    assert (pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0
    assert (pow(p, 6, r) + 1) % r == 0
    assert (pow(p, 12, r) - 1) % r == 0
    assert (pow(p, 6, r) - 1) % r != 0  # exact embedding degree 12

print("PASS: Exact k=12 final-exponentiation cyclotomic splitting verified on BN254 and BLS12-381.")
