#!/usr/bin/env python3
"""Verify 50/50 Joye-Quisquater/Sylvester projective additions on U^3 + V^3 = d*W^3 over F_10007."""
p, d = 10007, 5
dinv = pow(d, -1, p)
pts = []
for U in range(1, 200):
    for V in range(1, 200):
        rhs = ((pow(U, 3, p) + pow(V, 3, p)) * dinv) % p
        W = pow(rhs, (2 * p - 1) // 3, p)
        if pow(W, 3, p) == rhs and W != 0:
            pts.append((U, V, W))
            if len(pts) >= 51: break
    if len(pts) >= 51: break
assert len(pts) == 51
for i in range(50):
    U1, V1, W1 = pts[i]
    U2, V2, W2 = pts[i + 1]
    U3 = (V1 * V1 * U2 * W2 - V2 * V2 * U1 * W1) % p
    V3 = (U1 * U1 * V2 * W2 - U2 * U2 * V1 * W1) % p
    W3 = (W1 * W1 * U2 * V2 - W2 * W2 * U1 * V1) % p
    assert (pow(U3, 3, p) + pow(V3, 3, p)) % p == (d * pow(W3, 3, p)) % p
print(f"PASS: 50/50 Joye-Quisquater/Sylvester projective additions verified on U^3+V^3={d}*W^3 over F_{p}")
