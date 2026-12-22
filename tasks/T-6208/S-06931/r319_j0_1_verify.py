#!/usr/bin/env python3
"""Verify 50/50 negation involutions and CM mu_3-automorphisms on U^3 + V^3 = d*W^3 over F_10009 (p = 1 mod 3)."""
p = 10009
w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
assert pow(w, 3, p) == 1 and w != 1
d = 5
dinv = pow(d, -1, p)
cbrt = {pow(x, 3, p): x for x in range(1, p)}
pts = []
for U in range(1, 200):
    for V in range(1, 200):
        rhs = ((pow(U, 3, p) + pow(V, 3, p)) * dinv) % p
        if rhs in cbrt:
            pts.append((U, V, cbrt[rhs]))
            if len(pts) >= 50: break
    if len(pts) >= 50: break
assert len(pts) == 50
for U, V, W in pts:
    assert (pow(V, 3, p) + pow(U, 3, p)) % p == (d * pow(W, 3, p)) % p
    assert (pow(U, 3, p) + pow(V, 3, p)) % p == (d * pow((w * W) % p, 3, p)) % p
print(f"PASS: 50/50 Fermat negation & CM mu_3-automorphisms verified on U^3+V^3={d}*W^3 over F_{p}")
