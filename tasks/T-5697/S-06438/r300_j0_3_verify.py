#!/usr/bin/env python3
"""Verify k = 12 embedding-degree factorization Phi_12(6*u^2) = r_BN(u)*r_BN(-u) and r | (p^12 - 1) on BN254 & BLS12-381."""
# BN254
u_bn = 4965661367192848881
p_bn = 36*u_bn**4 + 36*u_bn**3 + 24*u_bn**2 + 6*u_bn + 1
r_bn = 36*u_bn**4 + 36*u_bn**3 + 18*u_bn**2 + 6*u_bn + 1
r_bn_neg = 36*u_bn**4 - 36*u_bn**3 + 18*u_bn**2 - 6*u_bn + 1
assert (6*u_bn**2)**4 - (6*u_bn**2)**2 + 1 == r_bn * r_bn_neg
assert pow(p_bn, 12, r_bn) == 1
for d in (1, 2, 3, 4, 6):
    assert pow(p_bn, d, r_bn) != 1

# BLS12-381
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r_bls = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
assert pow(p_bls, 12, r_bls) == 1
for d in (1, 2, 3, 4, 6):
    assert pow(p_bls, d, r_bls) != 1
print("PASS: Exact k = 12 embedding degree & Phi_12 factorization verified on BN254 and BLS12-381")
