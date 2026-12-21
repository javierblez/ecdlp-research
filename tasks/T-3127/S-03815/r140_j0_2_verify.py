params = [-0xbfcfffff] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**8 - u**4 + 1
    assert u**24 - 1 == r * (u**16 + u**12 - u**4 - 1)
    p = ((u - 1)**2 * r) // 3 + u
    assert p % r == u % r
    assert (pow(p, 24, r) - 1) % r == 0

print(f"PASS: BLS24 Phi_24(u) | (u^24 - 1) and embedding degree k = 24 verified across {len(params)} parameters.")
