#!/usr/bin/env python3
"""Verify Vieta collinearity & group-law closure P1 + P2 + P3 = O of the three j=0 2-torsion points over 6 primes."""
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

primes = [103, 127, 151, 163, 193, 211]
checked = 0
for p in primes:
    w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    w2 = (w * w) % p
    for r in (2, 3, 5, 7, 11):
        b = (-pow(r, 3, p)) % p
        r0, r1, r2 = r, (w * r) % p, (w2 * r) % p
        assert (r0 + r1 + r2) % p == 0
        assert (r0 * r1 + r1 * r2 + r2 * r0) % p == 0
        assert (r0 * r1 * r2) % p == (-b) % p
        P1, P2, P3 = (r0, 0), (r1, 0), (r2, 0)
        assert ec_add(P1, P2, p) == P3
        assert ec_add(ec_add(P1, P2, p), P3, p) is None
        checked += 1
print(f"PASS: Verified {checked}/{checked} j=0 2-torsion Vieta & group-law P1+P2+P3=O closures across {len(primes)} primes")
