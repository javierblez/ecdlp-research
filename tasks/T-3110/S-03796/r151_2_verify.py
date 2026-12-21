p, A, B = 2003, 2, 7
pts = []
for x in range(p):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs and y != 0:
        pts.append((x, y))
    if len(pts) >= 200: break

for x, y in pts:
    t = lambda X, Y: (2 * y * (Y - y) - (3 * x * x + A) * (X - x)) % p
    assert t(x, y) == 0
    assert t(x, (-y) % p) == (-4 * y * y) % p

print(f"PASS: Miller tangent line-function vanishing t(P) = 0 and reflection value t(-P) = -4*y^2 verified on {len(pts)} points mod {p}.")
