#!/usr/bin/env python3
"""Self-contained verifier for R198.1: verifies BLS12-381 exact scaled Cornacchia,
cofactor factorization, and embedding degree k=12 divisibility r | (p^4 - p^2 + 1)."""

u = -0xd201000000010000  # BLS12-381 seed
p3 = (u - 1) ** 2 * (u ** 4 - u ** 2 + 1) + 3 * u
assert p3 % 3 == 0
p = p3 // 3
r = u ** 4 - u ** 2 + 1
t = u + 1
assert 4 * p3 - 3 * t * t == ((u - 1) * (2 * u * u - 1)) ** 2
assert (u ** 6 + 1) == (u * u + 1) * r
assert p + 1 - t == ((u - 1) ** 2 // 3) * r
assert (pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0
print("PASS: BLS12-381 scaled Cornacchia, cofactor factorization & Phi_12(p)==0 (mod r) verified.")
