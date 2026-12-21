for x in range(-10, 11):
    p = x*x + x + 1
    t = x + 1
    n = x*x + 1
    assert p + 1 - t == n
    assert p*p + 1 == n * (x*x + 2*x + 2)
    assert (pow(p, 4, n) - 1) % n == 0

print("PASS: MNT4 polynomial order and Phi_4(p) = (x^2 + 1)*(x^2 + 2x + 2) (k = 4) verified across 21 parameters.")
