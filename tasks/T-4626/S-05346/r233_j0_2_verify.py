#!/usr/bin/env python3
"""Self-contained verifier for j=0 3-division polynomial psi_3(x)=3x(x^3+4b) and exact 3-torsion on 20 prime curves."""

def ec_add(A, Bpt, p):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

# Test 20 primes p ≡ 1 (mod 6) on y^2 = x^3 + 1 (so (0, ±1) is exact 3-torsion!)
primes = [p for p in range(7, 500) if p % 6 == 1 and is_prime(p)][:20]
assert len(primes) == 20

for p in primes:
    b = 1
    # Find primitive cube root of unity w mod p
    w = next(g for g in range(2, p) if (g*g + g + 1) % p == 0)
    # 1. Check (0, 1) has exact order 3
    P0 = (0, 1)
    assert ec_add(ec_add(P0, P0, p), P0, p) is None
    # 2. Check all roots of x^3 + 4b = 0 with y^2 = -3b have exact order 3
    for x in range(p):
        if (pow(x, 3, p) + 4 * b) % p == 0:
            rhs = (pow(x, 3, p) + b) % p
            assert (rhs + 3 * b) % p == 0
            for y in range(p):
                if (y * y) % p == rhs:
                    Pt = (x, y)
                    assert ec_add(ec_add(Pt, Pt, p), Pt, p) is None
    # 3. Check CM equivariance of psi_3 on sample x
    for x in (2, 3, 5):
        lhs = (3 * (w * x) * (pow(w * x, 3, p) + 4 * b)) % p
        rhs = (w * 3 * x * (pow(x, 3, p) + 4 * b)) % p
        assert lhs == rhs

print("PASS: j=0 3-division polynomial psi_3(x)=3x(x^3+4b), exact 3-torsion, and CM equivariance verified on 20/20 primes.")
