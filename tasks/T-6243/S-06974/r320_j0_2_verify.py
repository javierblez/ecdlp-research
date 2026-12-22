#!/usr/bin/env python3
"""Verify sqrt(3) quadratic factorization of j=0 4-torsion polynomial across 25 primes p = +-1 (mod 12)."""
def is_prime(m):
    if m < 2: return False
    for d in range(2, int(m ** 0.5) + 1):
        if m % d == 0: return False
    return True

primes = [q for q in range(1000, 3000) if is_prime(q) and q % 12 in (1, 11)][:25]
assert len(primes) == 25
for q in primes:
    # Find s with s^2 = 3 mod q
    s = next(a for a in range(1, q) if (a * a) % q == 3)
    b = 7
    for x in range(1, 11):
        lhs = (pow(x, 6, q) + 20 * b * pow(x, 3, q) - 8 * b * b) % q
        rhs = ((pow(x, 3, q) + (10 - 6 * s) * b) * (pow(x, 3, q) + (10 + 6 * s) * b)) % q
        assert lhs == rhs
print("PASS: 25/25 primes p=+-1 (mod 12) verify sqrt(3) factorization of j=0 4-torsion polynomial")
