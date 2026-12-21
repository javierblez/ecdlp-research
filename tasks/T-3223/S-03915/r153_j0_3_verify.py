for name, u in [("BLS12-381", -0xd201000000010000), ("BLS12-377", 0x8508c00000000001)]:
    r = u**4 - u**2 + 1
    t = u + 1
    assert ((u - 1)**2 * r) % 3 == 0
    p = ((u - 1)**2 * r) // 3 + u
    assert 3 * (4 * p - t**2) == ((u - 1) * (2 * u**2 - 1))**2

print("PASS: Exact BLS12 CM discriminant 3*(4*p - t^2) = ((u-1)*(2*u^2-1))^2 verified on real BLS12-381 and BLS12-377.")
