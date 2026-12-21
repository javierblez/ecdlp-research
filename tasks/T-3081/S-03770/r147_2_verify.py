p = 2003
A, B = 2, 7
pts = []
for x in range(p):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        pts.append((x, y))
    if len(pts) >= 200:
        break

assert len(pts) == 200
for x, y in pts:
    ny = (-y) % p
    assert (ny * ny) % p == (x**3 + A * x + B) % p
    assert (-ny) % p == y

print(f"PASS: Weierstrass negation involution (-y)^2 = y^2 and -(-y) = y verified on {len(pts)} points mod {p}.")
