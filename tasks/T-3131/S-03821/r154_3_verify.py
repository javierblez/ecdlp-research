for x in range(-10, 11):
    p = 4*x*x + 1
    t = 1 - 2*x
    assert 3 * (4 * p - t * t) == (6 * x + 1) ** 2 + 8

print("PASS: MNT6 Pell-equation CM discriminant identity 3*(4*p - t^2) = (6*x + 1)^2 + 8 verified across 21 parameters.")
