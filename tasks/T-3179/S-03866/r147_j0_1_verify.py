p, b = 2003, 7
b_iso = (-27 * b) % p
mapped = 0
for x in range(1, p):
    rhs = (x**3 + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        inv_x2 = pow(x * x, -1, p)
        inv_x3 = (inv_x2 * pow(x, -1, p)) % p
        X = ((x**3 + 4 * b) * inv_x2) % p
        Y = (y * (x**3 - 8 * b) * inv_x3) % p
        assert (Y * Y - (X**3 + b_iso)) % p == 0
        mapped += 1
        if mapped >= 200: break

assert mapped == 200
print(f"PASS: j=0 Velu 3-isogeny E(y^2=x^3+7) -> E'(Y^2=X^3-189) mapped {mapped}/200 points mod {p}.")
