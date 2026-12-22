#!/usr/bin/env python3
"""Verify 50/50 Cauchy/Desboves projective doublings on U^3 + V^3 = d*W^3 over F_10007."""
p, d = 10007, 5
dinv = pow(d, -1, p)
pts = []
for U in range(1, 200):
    for V in range(1, 200):
        rhs = ((pow(U, 3, p) + pow(V, 3, p)) * dinv) % p
        W = pow(rhs, (2 * p - 1) // 3, p)
        if pow(W, 3, p) == rhs and W != 0:
            pts.append((U, V, W))
            if len(pts) >= 50: break
    if len(pts) >= 50: break
assert len(pts) == 50
for U, V, W in pts:
    U2 = (U * (pow(U, 3, p) + 2 * pow(V, 3, p))) % p
    V2 = (-V * (2 * pow(U, 3, p) + pow(V, 3, p))) % p
    W2 = (W * (pow(U, 3, p) - pow(V, 3, p))) % p
    assert (pow(U2, 3, p) + pow(V2, 3, p)) % p == (d * pow(W2, 3, p)) % p
print(f"PASS: 50/50 Cauchy/Desboves projective doublings verified on U^3+V^3={d}*W^3 over F_{p}")
