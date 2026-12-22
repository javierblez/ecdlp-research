#!/usr/bin/env python3
"""Self-contained verifier for exact Curve25519 <-> Ed25519 birational equivalence."""

P = (1 << 255) - 19
A_M = 486662
A_E = P - 1
D_E = (-121665 * pow(121666, -1, P)) % P
# Exact sqrt(-(A_M + 2)) mod P scaling factor B = -(A_M + 2) -> c = sqrt(-486664)
NEG_A2 = (-486664) % P
C_SCALE = pow(NEG_A2, (P + 3) // 8, P)
if (C_SCALE * C_SCALE) % P != NEG_A2:
    C_SCALE = (C_SCALE * pow(2, (P - 1) // 4, P)) % P
assert (C_SCALE * C_SCALE) % P == NEG_A2

def ed_add(P1, P2):
    x1, y1 = P1; x2, y2 = P2
    dxxyy = (D_E * x1 * x2 * y1 * y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + dxxyy) % P, -1, P)) % P
    y3 = ((y1 * y2 - A_E * x1 * x2) * pow((1 - dxxyy) % P, -1, P)) % P
    return (x3, y3)

By = (4 * pow(5, -1, P)) % P
Bx_sq = ((By * By - 1) * pow((D_E * By * By + 1) % P, -1, P)) % P
Bx = pow(Bx_sq, (P + 3) // 8, P)
if (Bx * Bx) % P != Bx_sq:
    Bx = (Bx * pow(2, (P - 1) // 4, P)) % P
if Bx & 1:
    Bx = P - Bx
B_pt = (Bx, By)

cur = B_pt
for i in range(20):
    x, y = cur
    # Map Ed25519 (x, y) -> Curve25519 (u, v)
    u = ((1 + y) * pow((1 - y) % P, -1, P)) % P
    v = (C_SCALE * u * pow(x, -1, P)) % P
    assert (v * v - (pow(u, 3, P) + A_M * u * u + u)) % P == 0
    # Map back Curve25519 (u, v) -> Ed25519 (x', y')
    y_back = ((u - 1) * pow((u + 1) % P, -1, P)) % P
    x_back = (C_SCALE * u * pow(v, -1, P)) % P
    assert (x_back, y_back) == (x, y)
    cur = ed_add(cur, B_pt)

print("PASS: Exact Curve25519 <-> Ed25519 birational map and inverse round-trip verified on 20/20 points.")
