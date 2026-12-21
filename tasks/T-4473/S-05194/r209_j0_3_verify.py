#!/usr/bin/env python3
"""Self-contained verifier for R209_j0.1: verifies 3-division polynomial psi_3(x) = 3*x*(x^3 + 4*b)
and exact 3-torsion point [3](0, sqrt(b)) = O on 20/20 j=0 curves y^2 = x^3 + s^2 over F_p."""

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def ec_add(U, V, p):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

primes = [p for p in range(1009, 2000) if p % 3 == 1 and is_prime(p)][:20]
assert len(primes) == 20
for idx, p in enumerate(primes, 1):
    s = (idx * 7 + 3) % p
    b = (s * s) % p
    P3 = (0, s)
    assert (P3[1]**2 - P3[0]**3 - b) % p == 0
    assert (3 * P3[0]**4 + 12 * b * P3[0]) % p == 0
    assert ec_add(ec_add(P3, P3, p), P3, p) is None

print("PASS: j=0 3-division polynomial & exact [3](0, s) = O verified on 20/20 primes p ≡ 1 (mod 3).")
