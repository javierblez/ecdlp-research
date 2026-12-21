# Real BLS12-381 seed u = -0xd201000000010000
u_381 = -0xd201000000010000
params = [u_381] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**4 - u**2 + 1
    t = u + 1
    assert ((u - 1)**2 * r) % 3 == 0
    p = ((u - 1)**2 * r) // 3 + u
    assert 3 * (p + 1 - t) == (u - 1)**2 * r
    assert (p + 1 - t) % r == 0

# Check exact BLS12-381 prime p and subgroup order r!
r_381 = u_381**4 - u_381**2 + 1
p_381 = ((u_381 - 1)**2 * r_381) // 3 + u_381
assert r_381 == 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
assert p_381 == 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
print("PASS: BLS12 group-order divisibility r | #E(F_p) verified on real BLS12-381 + 19 parameters.")
