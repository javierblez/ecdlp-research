#!/usr/bin/env python3
"""Self-contained verifier for R196_j0.3: verifies p^6 - 1 = (p^3 - 1)(p^3 + 1)
and exact r | Phi_12(p) = p^4 - p^2 + 1 on BN254 and BLS12-381 parameters."""

# BN254 seed u = 4965661367192848881
u_bn = 4965661367192848881
p_bn = 36*u_bn**4 + 36*u_bn**3 + 24*u_bn**2 + 6*u_bn + 1
r_bn = 36*u_bn**4 + 36*u_bn**3 + 18*u_bn**2 + 6*u_bn + 1
assert p_bn == 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
assert r_bn == 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001
assert p_bn**6 - 1 == (p_bn**3 - 1) * (p_bn**3 + 1)
assert (p_bn**4 - p_bn**2 + 1) % r_bn == 0

# BLS12-381 seed u = -0xd201000000010000
u_bls = -0xd201000000010000
r_bls = u_bls**4 - u_bls**2 + 1
assert ((u_bls - 1)**2 * r_bls) % 3 == 0
p_bls = ((u_bls - 1)**2 * r_bls) // 3 + u_bls
assert p_bls == 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
assert r_bls == 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
assert p_bls**6 - 1 == (p_bls**3 - 1) * (p_bls**3 + 1)
assert (p_bls**4 - p_bls**2 + 1) % r_bls == 0

print("PASS: Conjugation factor and exact r | Phi_12(p) verified on BN254 and BLS12-381.")
