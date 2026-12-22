#!/usr/bin/env python3
"""Verify CM [omega] equivariance psi_3(omega*x) = omega*psi_3(x) and [omega]-stability of E[3] across 6 primes."""
primes = [103, 127, 151, 163, 193, 211]
checked = 0
for p in primes:
    omega = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    assert pow(omega, 3, p) == 1
    b = 4
    psi3 = lambda x: (3 * x * (pow(x, 3, p) + 4 * b)) % p
    for x in range(p):
        assert psi3((omega * x) % p) == (omega * psi3(x)) % p
        if psi3(x) == 0:
            assert psi3((omega * x) % p) == 0
        checked += 1
print(f"PASS: Verified psi_3(omega*x) = omega*psi_3(x) across all {checked} field elements over {len(primes)} primes")
