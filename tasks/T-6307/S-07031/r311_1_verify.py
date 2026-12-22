#!/usr/bin/env python3
"""Verify 25/25 Pohlig-Hellman subgroup projections on composite-order curve y^2 = x^3 + 7 / F_1019 (order 1020 = 17*60)."""
p = 1019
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
def mul(k, P):
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

n1, n2 = 17, 60
G = None
for x in range(p):
    rhs = (pow(x, 3, p) + 7) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            cand = (x, y)
            if mul(n1 * n2, cand) is None and mul(n1, cand) is not None and mul(n2, cand) is not None:
                G = cand; break
assert G is not None
for i in range(1, 26):
    d = (i * 37 + 11) % (n1 * n2)
    Q = mul(d, G)
    d1 = d % n1
    assert mul(n2, Q) == mul(d1, mul(n2, G))
print(f"PASS: 25/25 Pohlig-Hellman subgroup projections verified on y^2=x^3+7/F_{p} (order {n1}*{n2}={n1*n2})")
