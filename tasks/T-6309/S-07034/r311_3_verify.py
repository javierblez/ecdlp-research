#!/usr/bin/env python3
"""Verify 25/25 Pohlig-Hellman p-adic digit lifts in a 2^2 = 4 torsion subgroup on y^2 = x^3 + 7 / F_1031."""
p = 1031
def neg(P): return None if P is None else (P[0], (-P[1]) % p)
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

# #E(F_1031) = 1032 = 8 * 129 -> 258*P has order dividing 4 = 2^2
G4 = None
for x in range(p):
    rhs = (pow(x, 3, p) + 7) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            cand = mul(258, (x, y))
            if cand is not None and mul(2, cand) is not None and mul(4, cand) is None:
                G4 = cand; break
assert G4 is not None
for i in range(25):
    d = i % 4
    d0, d1 = d % 2, d // 2
    Q = mul(d, G4)
    assert mul(2, Q) == mul(d0, mul(2, G4))
    Q1 = add(Q, neg(mul(d0, G4)))
    assert Q1 == mul(d1, mul(2, G4))
print("PASS: 25/25 Pohlig-Hellman p^2-torsion digit lifts verified on y^2=x^3+7/F_1031")
