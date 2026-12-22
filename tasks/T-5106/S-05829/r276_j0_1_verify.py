#!/usr/bin/env python3
"""Verify exact splitting of the j=0 2-torsion cubic x^3 + b = (x-r)(x-omega*r)(x-omega^2*r) over 6 primes p = 1 (mod 3)."""
primes = [103, 127, 151, 163, 193, 211]
checked = 0
for p in primes:
    omega = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert (omega * omega + omega + 1) % p == 0
    for r in (2, 3, 5, 7):
        b = (-pow(r, 3, p)) % p
        for x in range(p):
            lhs = (pow(x, 3, p) + b) % p
            rhs = ((x - r) * (x - omega * r) * (x - omega * omega * r)) % p
            assert lhs == rhs
            checked += 1
print(f"PASS: Exhaustively verified j=0 2-torsion cubic splitting across {checked} evaluations over {len(primes)} primes")
