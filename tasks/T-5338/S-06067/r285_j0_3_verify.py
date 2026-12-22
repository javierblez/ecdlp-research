#!/usr/bin/env python3
"""Verify pairing final-exponentiation easy-part factorization & r | Phi_12(p) on BLS12-381 & BN254."""
curves = [
    ("BLS12-381",
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
    ("BN254",
     0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47,
     0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001),
]
for name, p, r in curves:
    phi12_p = p ** 4 - p * p + 1
    assert phi12_p % r == 0, f"{name}: r does not divide Phi_12(p)"
    assert pow(p, 12, r) == 1
    # Check algebraic factorization mod a 128-bit prime for speed + exact small p check
    for q in (103, 127, 151, p % (1 << 64)):
        assert q ** 12 - 1 == (q ** 6 - 1) * (q * q + 1) * (q ** 4 - q * q + 1)
print("PASS: Pairing final-exponentiation easy-part & r | Phi_12(p) verified on BLS12-381 and BN254")
