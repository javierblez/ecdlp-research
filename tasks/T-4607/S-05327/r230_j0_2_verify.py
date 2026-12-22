#!/usr/bin/env python3
"""Self-contained verifier for Ed25519 twisted Edwards complete addition, negation, and zero-d doubling."""
import random

P = (1 << 255) - 19
A = P - 1  # -1 mod P
D = (-121665 * pow(121666, -1, P)) % P

def ed_on_curve(pt):
    x, y = pt
    return (A * x * x + y * y - (1 + D * x * x * y * y)) % P == 0

def ed_add(P1, P2):
    x1, y1 = P1; x2, y2 = P2
    dxxyy = (D * x1 * x2 * y1 * y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + dxxyy) % P, -1, P)) % P
    y3 = ((y1 * y2 - A * x1 * x2) * pow((1 - dxxyy) % P, -1, P)) % P
    return (x3, y3)

def ed_dbl_zero_d(Pt):
    x, y = Pt
    ax2 = (A * x * x) % P
    y2 = (y * y) % P
    x3 = ((2 * x * y) * pow((ax2 + y2) % P, -1, P)) % P
    y3 = ((y2 - ax2) * pow((2 - ax2 - y2) % P, -1, P)) % P
    return (x3, y3)

# Standard Ed25519 base point
By = (4 * pow(5, -1, P)) % P
Bx_sq = ((By * By - 1) * pow((D * By * By + 1) % P, -1, P)) % P
Bx = pow(Bx_sq, (P + 3) // 8, P)
if (Bx * Bx) % P != Bx_sq:
    Bx = (Bx * pow(2, (P - 1) // 4, P)) % P
if Bx & 1:
    Bx = P - Bx
B_pt = (Bx, By)
assert ed_on_curve(B_pt)

cur = B_pt
for i in range(20):
    assert ed_on_curve(cur)
    neg = ((-cur[0]) % P, cur[1])
    assert ed_on_curve(neg)
    assert ed_add(cur, neg) == (0, 1)
    d1 = ed_add(cur, cur)
    d2 = ed_dbl_zero_d(cur)
    assert d1 == d2 and ed_on_curve(d1)
    cur = ed_add(cur, B_pt)

print("PASS: Ed25519 twisted Edwards complete addition, negation, and zero-d doubling verified on 20/20 points.")
