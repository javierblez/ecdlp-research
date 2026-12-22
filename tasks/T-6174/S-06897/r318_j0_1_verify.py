#!/usr/bin/env python3
"""Verify 50/50 birational maps from twisted Fermat cubic U^3 + V^3 = d*W^3 to Y^2 = X^3 - 432*d^2 over F_10007."""
p = 10007
d = 5
b = (-432 * d * d) % p
pts = []
for U in range(1, p):
    for V in range(1, 20):
        if (U + V) % p == 0: continue
        rhs = ((pow(U, 3, p) + pow(V, 3, p)) * pow(d, -1, p)) % p
        # p = 2 mod 3 => unique cube root rhs^((2p-1)//3)
        W = pow(rhs, (2 * p - 1) // 3, p)
        if pow(W, 3, p) == rhs:
            inv_uv = pow(U + V, -1, p)
            X = (12 * d * W * inv_uv) % p
            Y = (36 * d * (U - V) * inv_uv) % p
            assert (Y * Y) % p == (pow(X, 3, p) + b) % p
            pts.append((U, V, W))
            if len(pts) >= 50: break
    if len(pts) >= 50: break
assert len(pts) == 50
print(f"PASS: 50/50 points mapped from Fermat cubic U^3+V^3={d}*W^3 to j=0 curve Y^2=X^3-432*{d}^2 over F_{p}")
