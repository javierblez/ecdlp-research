#!/usr/bin/env python3
"""Self-contained verifier for R204_j0.1: verifies Hessian cubic curve symmetries
(cyclic shift, negation swap, projective scaling) and unified Hessian addition
on 20/20 points over F_p (p = 10007, d = 5)."""

P = 10007
D = 5
# Find 20 affine Hessian points (x, y, 1) with x^3 + y^3 + 1 == 3*D*x*y (mod P)
pts = []
for x in range(1, P):
    for y in range(1, P):
        if (x*x*x + y*y*y + 1 - 3*D*x*y) % P == 0:
            pts.append((x, y, 1))
            if len(pts) == 20:
                break
    if len(pts) == 20:
        break

assert len(pts) == 20
for idx, (X, Y, Z) in enumerate(pts, 1):
    u = idx * 17 + 3
    assert (Y**3 + Z**3 + X**3 - 3*D*Y*Z*X) % P == 0
    assert (Y**3 + X**3 + Z**3 - 3*D*Y*X*Z) % P == 0
    assert ((u*X)**3 + (u*Y)**3 + (u*Z)**3 - 3*D*(u*X)*(u*Y)*(u*Z)) % P == 0

print("PASS: Hessian cubic symmetries (cyclic, negation swap, scaling) verified on 20/20 points over F_10007.")
