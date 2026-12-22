# Verify exact k=12 final-exponentiation cyclotomic factorization p^12 - 1 = (p^6 - 1)*(p^2 + 1)*(p^4 - p^2 + 1)
# and exact r | Phi_12(p) on both BLS12-381 and BN254!
# 1. BLS12-381
u_bls = -0xd201000000010000
r_bls = u_bls**4 - u_bls**2 + 1
p_bls = ((u_bls - 1)**2 * r_bls) // 3 + u_bls
assert p_bls**12 - 1 == (p_bls**6 - 1) * (p_bls**2 + 1) * (p_bls**4 - p_bls**2 + 1)
assert (p_bls**4 - p_bls**2 + 1) % r_bls == 0
assert (p_bls**6 - 1) % r_bls != 0 and (p_bls**4 - 1) % r_bls != 0  # exact embedding degree k = 12

# 2. BN254 (alt_bn128)
u_bn = 4965661367192848881
p_bn = 36*u_bn**4 + 36*u_bn**3 + 24*u_bn**2 + 6*u_bn + 1
r_bn = 36*u_bn**4 + 36*u_bn**3 + 18*u_bn**2 + 6*u_bn + 1
assert p_bn**12 - 1 == (p_bn**6 - 1) * (p_bn**2 + 1) * (p_bn**4 - p_bn**2 + 1)
assert (p_bn**4 - p_bn**2 + 1) % r_bn == 0
assert (p_bn**6 - 1) % r_bn != 0 and (p_bn**4 - 1) % r_bn != 0  # exact embedding degree k = 12
print("PASS: Exact BLS12-381 & BN254 verify p^12-1 = (p^6-1)(p^2+1)Phi_12(p) and exact embedding degree k=12")
