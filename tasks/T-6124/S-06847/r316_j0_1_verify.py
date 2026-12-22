#!/usr/bin/env python3
"""Verify exact Velu 2-isogeny from y^2 = x^3 - r^3 (j=0) to Y^2 = X^3 - 15*r^2*X - 22*r^3 (j=54000) over F_p."""
p = 10007  # 10007 = 2 mod 3, so every element has a unique cube root
b = 7
r = (-pow(b, (2 * p - 1) // 3, p)) % p
assert (pow(r, 3, p) + b) % p == 0
A_p = (-15 * r * r) % p
B_p = (-22 * pow(r, 3, p)) % p

pts = []
for x in range(p):
    if x == r: continue
    rhs = (pow(x, 3, p) + b) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            pts.append((x, y))
            if len(pts) >= 50: break

assert len(pts) == 50
for x, y in pts:
    t = (x - r) % p
    tinv = pow(t, -1, p)
    X = (x + 3 * r * r * tinv) % p
    Y = (y * (1 - 3 * r * r * tinv * tinv)) % p
    assert (Y * Y) % p == (pow(X, 3, p) + A_p * X + B_p) % p
print(f"PASS: 50/50 points mapped via Velu 2-isogeny from y^2=x^3+7 (j=0) to Y^2=X^3+{A_p}X+{B_p} (j=54000) over F_{p}")
