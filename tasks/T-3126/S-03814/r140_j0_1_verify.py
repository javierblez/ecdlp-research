# Real BLS24-315 seed u = -0xbfcfffff (and 19 other u = 1 mod 3 parameters)
params = [-0xbfcfffff] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**8 - u**4 + 1
    t = u + 1
    assert ((u - 1)**2 * r) % 3 == 0
    p = ((u - 1)**2 * r) // 3 + u
    assert 3 * (p + 1 - t) == (u - 1)**2 * r
    assert (p + 1 - t) % r == 0

print(f"PASS: BLS24 group-order divisibility r | #E(F_p) verified across {len(params)} parameters (including BLS24-315 seed).")
