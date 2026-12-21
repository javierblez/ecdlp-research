p, a, b = 2003, 2, 7
def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 + ((x1 * x2 - a)**2 - 4 * b * (x1 + x2))) % p

pts = []
for x in range(p):
    rhs = (x**3 + a * x + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs and y != 0:
        pts.append((x, y))
    if len(pts) >= 200: break

for x, y in pts:
    lam = ((3 * x * x + a) * pow(2 * y, p - 2, p)) % p
    x2P = (lam * lam - 2 * x) % p
    # Semaev f_3(x, x, x_{2P}) == 0 and collapses to -4*(x^3 + a*x + b)*x_{2P} + (x^2 - a)^2 - 8*b*x == 0
    assert f3(x, x, x2P) == 0
    assert (-4 * (x**3 + a * x + b) * x2P + (x * x - a)**2 - 8 * b * x) % p == 0

print(f"PASS: Semaev f_3(x, x, x_2P) = 0 exact doubling-formula collapse verified on {len(pts)}/200 points mod {p}.")
