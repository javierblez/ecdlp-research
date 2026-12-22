#!/usr/bin/env python3
"""Self-contained verifier for R213_j0: verifies twisted Edwards curve symmetries
and complete Edwards addition on 20/20 RFC 8032 Ed25519 points (-x^2 + y^2 = 1 + d*x^2*y^2)."""

P = (1 << 255) - 19
D = (-121665 * pow(121666, -1, P)) % P
BY = (4 * pow(5, -1, P)) % P
# Recover BX from -x^2 + y^2 = 1 + D*x^2*y^2 => x^2 = (y^2 - 1)/(D*y^2 + 1)
x2 = ((BY * BY - 1) * pow(D * BY * BY + 1, -1, P)) % P
BX = pow(x2, (P + 3) // 8, P)
if (BX * BX - x2) % P != 0:
    BX = (BX * pow(2, (P - 1) // 4, P)) % P
if BX % 2 == 1:
    BX = P - BX

def ed_add(U, V):
    x1, y1 = U; x2, y2 = V
    t = (D * x1 * x2 * y1 * y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + t, -1, P)) % P
    y3 = ((y1 * y2 + x1 * x2) * pow(1 - t, -1, P)) % P
    return (x3, y3)

cur = (BX, BY)
for i in range(1, 21):
    x, y = cur
    assert ((-x*x + y*y) - (1 + D*x*x*y*y)) % P == 0
    neg = ((-x) % P, y)
    assert ed_add(cur, neg) == (0, 1)
    assert (((-x)**2 * -1 + (-y)**2) - (1 + D*x*x*y*y)) % P == 0
    cur = ed_add(cur, (BX, BY))

print("PASS: Ed25519 twisted Edwards negation, 2-torsion symmetry, and complete addition verified on 20/20 points.")
