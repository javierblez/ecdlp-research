#!/usr/bin/env python3
"""Verify j=0 3-division polynomial psi_3(x) = 3*x*(x^3 + 4*b) roots are exact 3-torsion points over F_p."""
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

def ec_mul(k, P, p):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

primes = [103, 127, 151, 163, 193, 211]
total_3tors = 0
for p in primes:
    b = 4  # square mod p (y = +-2 at x=0)
    roots = []
    for x in range(p):
        psi3 = (3 * pow(x, 4, p) + 12 * b * x) % p
        psi3_fac = (3 * x * (pow(x, 3, p) + 4 * b)) % p
        assert psi3 == psi3_fac
        if psi3 == 0:
            rhs = (pow(x, 3, p) + b) % p
            for y in range(p):
                if (y * y) % p == rhs:
                    P = (x, y)
                    assert ec_mul(3, P, p) is None, f"p={p}, P={P} not 3-torsion!"
                    roots.append(P)
                    total_3tors += 1
    assert len(roots) >= 2, f"Expected at least 2 rational 3-torsion points for p={p}"
print(f"PASS: Verified {total_3tors} exact rational 3-torsion points from psi_3(x)=3*x*(x^3+4*b) across {len(primes)} primes")
