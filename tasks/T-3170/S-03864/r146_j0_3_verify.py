p = 2003
curves_checked = 0
for r in range(1, 15):
    A, B = (3 * r) % p, (3 * r * r) % p
    A_iso, B_iso, C_iso = A, (-4 * B) % p, (-4 * A * B) % p
    # Check dual 2-torsion kernel X = -A is a root of X^3 + A*X^2 - 4B*X - 4AB
    X0 = (-A) % p
    assert (X0**3 + A_iso * X0**2 + B_iso * X0 + C_iso) % p == 0
    # Check factorization across 50 random X values
    for X in range(50):
        lhs = (X**3 + A_iso * X**2 + B_iso * X + C_iso) % p
        rhs = ((X + A) * (X * X - 4 * B)) % p
        assert lhs == rhs
    curves_checked += 1
    if curves_checked == 10: break

assert curves_checked == 10
print(f"PASS: Dual 2-torsion factorization & kernel (-A, 0) verified across {curves_checked} curves mod {p}.")
