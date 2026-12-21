params = [-0xbfcfffff] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**8 - u**4 + 1
    t = u + 1
    p = ((u - 1)**2 * r) // 3 + u
    assert 12 * p - 3 * t * t == ((u - 1) * (2 * u**4 - 1)) ** 2
    assert ((u - 1) * (2 * u**4 - 1)) % 3 == 0
    y = ((u - 1) * (2 * u**4 - 1)) // 3
    assert 4 * p == t * t + 3 * y * y

print(f"PASS: BLS24 exact D = -3 CM equation 4*p = t^2 + 3*y^2 verified across {len(params)} parameters.")
