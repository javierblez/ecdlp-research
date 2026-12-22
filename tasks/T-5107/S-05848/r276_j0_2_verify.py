#!/usr/bin/env python3
"""Verify j=0 2-torsion cubic discriminant ((r-wr)(r-w^2r)(wr-w^2r))^2 == -27*b^2 across 6 primes."""
primes = [103, 127, 151, 163, 193, 211]
checked = 0
for p in primes:
    w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    w2 = (w * w) % p
    for r in range(1, p):
        b = (-pow(r, 3, p)) % p
        r0, r1, r2 = r, (w * r) % p, (w2 * r) % p
        disc = pow(((r0 - r1) * (r0 - r2) * (r1 - r2)) % p, 2, p)
        assert disc == (-27 * b * b) % p
        assert (16 * disc) % p == (-432 * b * b) % p
        checked += 1
print(f"PASS: Verified j=0 cubic discriminant -27*b^2 (Delta=-432*b^2) across all {checked} nonzero roots over {len(primes)} primes")
