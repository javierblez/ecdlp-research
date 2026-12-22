#!/usr/bin/env python3
"""Verify 50/50 kernel translation invariances phi(P + T) = phi(P) on y^2 = x^3 + 7 / F_10007."""
p = 10007
b = 7
r = (-pow(b, (2 * p - 1) // 3, p)) % p
assert (pow(r, 3, p) + b) % p == 0
T = (r, 0)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def phi_x(x):
    return (x + 3 * r * r * pow(x - r, -1, p)) % p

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
for P in pts:
    PT = add(P, T)
    assert ((P[0] - r) * (PT[0] - r)) % p == (3 * r * r) % p
    assert phi_x(P[0]) == phi_x(PT[0])
print("PASS: 50/50 Velu 2-isogeny kernel translations phi(P + T) = phi(P) verified over F_10007")
