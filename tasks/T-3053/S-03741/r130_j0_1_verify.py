import random

# Hessian curve X^3 + Y^3 + Z^3 = 3*D*X*Y*Z over F_p (p = 1 mod 3)
p = 1009  # 1009 = 1 mod 3
# Find primitive cube root of unity omega
omega = None
for g in range(2, p):
    w = pow(g, (p - 1) // 3, p)
    if w != 1:
        omega = w
        break
assert pow(omega, 3, p) == 1 and (omega * omega + omega + 1) % p == 0

D = 5
def on_hessian(P):
    X, Y, Z = P
    return (X**3 + Y**3 + Z**3 - 3 * D * X * Y * Z) % p == 0

pts = []
for x in range(p):
    for y in range(p):
        if (x**3 + y**3 + 1 - 3 * D * x * y) % p == 0:
            pts.append((x, y, 1))
        if len(pts) >= 200:
            break
    if len(pts) >= 200:
        break

assert len(pts) >= 150
rng = random.Random(13001)
for X, Y, Z in pts:
    assert on_hessian((X, Y, Z))
    # S_3 permutations
    for perm in [(X, Y, Z), (X, Z, Y), (Y, X, Z), (Y, Z, X), (Z, X, Y), (Z, Y, X)]:
        assert on_hessian(perm)
    # Projective scaling
    lam = rng.randint(2, p - 1)
    assert on_hessian(((lam * X) % p, (lam * Y) % p, (lam * Z) % p))
    # mu_3 CM / 3-torsion translation
    assert on_hessian((X, (omega * Y) % p, (omega * omega * Z) % p))

print(f"PASS: Hessian S_3 symmetry, projective homogeneity, and mu_3 invariance verified on {len(pts)} points mod {p}.")
