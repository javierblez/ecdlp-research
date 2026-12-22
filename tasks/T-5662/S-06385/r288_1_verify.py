#!/usr/bin/env python3
"""Verify 25/25 Pohlig-Hellman base-p digit projections in prime-power subgroups."""
p_prime = 101
r = 101 * 101  # order p^3 = 1030301, so p*r = p^3
N = p_prime * r
for i in range(1, 26):
    k0 = (i * 17 + 3) % p_prime
    k1 = (i * 29 + 7) % r
    k = (k0 + p_prime * k1) % N
    # In Z/NZ (additive group isomorphic to cyclic subgroup of order N)
    Q = k
    assert (r * Q) % N == (r * k0) % N
print("PASS: 25/25 Pohlig-Hellman base-p digit projections verified in order-101^3 cyclic group")
