p = 2003
r = 5
A, B = (3 * r) % p, (3 * r * r) % p
A_iso, B_iso, C_iso = A, (-4 * B) % p, (-4 * A * B) % p

mapped = 0
for x in range(1, p):
    rhs = (x**3 + A * x * x + B * x) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        inv_x = pow(x, -1, p)
        X = (x + B * inv_x) % p
        Y = (y * (1 - B * inv_x * inv_x)) % p
        assert (Y * Y - (X**3 + A_iso * X * X + B_iso * X + C_iso)) % p == 0
        mapped += 1
        if mapped >= 200: break

assert mapped == 200
print(f"PASS: Full Velu 2-isogeny E -> E/<(0,0)> mapped {mapped}/200 points onto Y^2 = X^3 + A*X^2 - 4B*X - 4AB mod {p}.")
