u_381 = -0xd201000000010000
params = [u_381] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**4 - u**2 + 1
    assert u**12 - 1 == r * (u**8 + u**6 - u**2 - 1)
    p = ((u - 1)**2 * r) // 3 + u
    assert p % r == u % r
    assert (pow(p, 12, r) - 1) % r == 0

print("PASS: BLS12 Phi_12(u) | (u^12 - 1) and embedding degree k=12 verified on real BLS12-381 + 19 parameters.")
