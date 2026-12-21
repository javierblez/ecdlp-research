u_381 = -0xd201000000010000
params = [u_381] + [3 * k + 1 for k in range(-9, 10)]
for u in params:
    r = u**4 - u**2 + 1
    t = u + 1
    p = ((u - 1)**2 * r) // 3 + u
    assert 12 * p - 3 * t * t == ((u - 1) * (2 * u * u - 1)) ** 2
    assert ((u - 1) * (2 * u * u - 1)) % 3 == 0
    y = ((u - 1) * (2 * u * u - 1)) // 3
    assert 4 * p == t * t + 3 * y * y

print("PASS: BLS12-381 exact D = -3 CM equation 4*p = t^2 + 3*y^2 verified on real BLS12-381 + 19 parameters.")
