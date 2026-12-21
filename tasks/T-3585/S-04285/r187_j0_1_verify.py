#!/usr/bin/env python3
"""Self-contained verifier for R187_j0.1: verifies BN family polynomial identities
and embedding degree k=12 divisibility n(u) | (p(u)^4 - p(u)^2 + 1) on BN254."""

u = 4965661367192848881  # BN254 seed
p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
t = 6*u**2 + 1
n = 36*u**4 + 36*u**3 + 18*u**2 + 6*u + 1
assert p + 1 - t == n
assert 4 * p - t * t == 3 * (6 * u * u + 4 * u + 1) ** 2
assert p - n == 6 * u * u
assert (pow(p, 4, n) - pow(p, 2, n) + 1) % n == 0
print("PASS: BN254 Cornacchia CM norm & Phi_12(p) == 0 (mod n) verified exactly.")
