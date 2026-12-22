#!/usr/bin/env python3
"""Verify cube-root bijection x -> x^3 and exact supersingular point count #E(F_p) = p + 1 across 25 primes p = 2 (mod 3)."""
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(5, 300) if is_prime(p) and p % 3 == 2][:25]
assert len(primes) == 25
for p in primes:
    m = (p - 2) // 3
    e = 2 * m + 1
    assert 3 * e == 1 + 2 * (p - 1)
    # Verify bijection on F_p
    for x in range(p):
        assert pow(pow(x, 3, p), e, p) == x
    # Verify exact point count #E(F_p) = p + 1 for y^2 = x^3 + 7
    cnt = 1 + sum(1 for x in range(p) for y in range(p) if (y*y - x*x*x - 7) % p == 0)
    assert cnt == p + 1
print("PASS: 25/25 supersingular j=0 primes (p = 2 mod 3) verify cube-root bijection & exact #E(F_p) = p + 1")
