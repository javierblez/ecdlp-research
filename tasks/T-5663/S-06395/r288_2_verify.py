#!/usr/bin/env python3
"""Verify 25/25 Pohlig-Hellman p-adic Hensel lift steps r*(Q - k0*P) = (r*p*k1)*P in order-p^3 subgroup."""
p = 101
r = p  # p^2 * r = p^3 = N
N = p ** 3
for i in range(1, 26):
    k0 = (i * 13 + 5) % p
    k1 = (i * 23 + 7) % p
    k2 = (i * 37 + 11) % p
    Q = (k0 + p * k1 + p * p * k2) % N
    assert (r * (Q - k0)) % N == (r * p * k1) % N
print("PASS: 25/25 Pohlig-Hellman Hensel lift steps verified in order-101^3 group")
