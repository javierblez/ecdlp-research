# Verify mu_3-orbit invariance (w*x)^3 + 4*b = x^3 + 4*b on non-vertical 3-torsion points over F_1009
p = 1009
omega = next(pow(g, (p - 1)//3, p) for g in range(2, p) if pow(g, (p - 1)//3, p) != 1)
assert pow(omega, 3, p) == 1

orbits_checked = 0
for b in range(1, 200):
    roots = [x for x in range(1, p) if (x**3 + 4 * b) % p == 0]
    if roots:
        assert len(roots) == 3
        x0 = roots[0]
        orbit = {(pow(omega, e, p) * x0) % p for e in (0, 1, 2)}
        assert orbit == set(roots)
        for x in orbit:
            assert (pow(omega * x % p, 3, p) + 4 * b) % p == 0
        orbits_checked += 1
assert orbits_checked >= 50
print(f"PASS: {orbits_checked} live j=0 curves over F_1009 verify exact mu_3-orbit partitioning of non-vertical 3-torsion x-roots")
