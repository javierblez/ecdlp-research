# Real BN254 parameter u = 4965661367192848881 plus 19 small integer parameters
bn_u = [4965661367192848881] + list(range(-9, 10))
for u in bn_u:
    p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
    t = 6*u**2 + 1
    n = 36*u**4 + 36*u**3 + 18*u**2 + 6*u + 1
    assert p + 1 - t == n
    assert 4 * p == t * t + 3 * (6*u**2 + 4*u + 1)**2

# Verify BN254 p and n match standard alt_bn128 constants!
u0 = 4965661367192848881
p_bn254 = 36*u0**4 + 36*u0**3 + 24*u0**2 + 6*u0 + 1
n_bn254 = 36*u0**4 + 36*u0**3 + 18*u0**2 + 6*u0 + 1
assert p_bn254 == 21888242871839275222246405745257275088696311157297823662689037894645226208583
assert n_bn254 == 21888242871839275222246405745257275088548364400416034343698204186575808495617
print("PASS: BN polynomial order and D=-3 CM identity verified on real BN254 (alt_bn128) + 19 parameters.")
