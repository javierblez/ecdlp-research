p, b = 2003, 7
pts = []
for x in range(p):
    rhs = (x**3 + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs and y != 0:
        pts.append((x, y))
    if len(pts) >= 200:
        break

for x, y in pts:
    lam = (3 * x * x * pow(2 * y, p - 2, p)) % p
    x3 = (lam * lam - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
    assert (2 * y * lam - 3 * x * x) % p == 0
    assert (y3 * y3 - (x3**3 + b)) % p == 0

print(f"PASS: j=0 affine tangent doubling closure verified on {len(pts)}/200 points mod {p}.")
