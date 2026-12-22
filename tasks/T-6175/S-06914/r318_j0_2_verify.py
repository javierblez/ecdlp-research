#!/usr/bin/env python3
"""Verify 50/50 inverse birational maps from Y^2 = X^3 - 432*d^2 to U^3 + V^3 = d*W^3 over F_10007."""
p = 10007
d = 5
b = (-432 * d * d) % p
pts = []
for X in range(1, p):
    rhs = (pow(X, 3, p) + b) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        Y = pow(rhs, (p + 1) // 4, p)
        if (Y * Y) % p == rhs:
            U = (36 * d + Y) % p
            V = (36 * d - Y) % p
            W = (6 * X) % p
            assert (pow(U, 3, p) + pow(V, 3, p)) % p == (d * pow(W, 3, p)) % p
            pts.append((X, Y))
            if len(pts) >= 50: break
assert len(pts) == 50
print(f"PASS: 50/50 inverse maps from Y^2=X^3-432*{d}^2 to Fermat cubic U^3+V^3={d}*W^3 verified over F_{p}")
