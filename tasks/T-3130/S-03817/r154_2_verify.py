for x in range(-10, 11):
    p = 4*x*x + 1
    t = 1 - 2*x
    n = 4*x*x + 2*x + 1
    assert p + 1 - t == n
    assert p*p - p + 1 == n * (4*x*x - 2*x + 1)
    assert (pow(p, 6, n) - 1) % n == 0

print("PASS: MNT6 polynomial order and Phi_6(p) = (4x^2 + 2x + 1)*(4x^2 - 2x + 1) (k = 6) verified across 21 parameters.")
