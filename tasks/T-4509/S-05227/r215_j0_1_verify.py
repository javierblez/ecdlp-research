#!/usr/bin/env python3
"""Self-contained verifier for R215_j0: verifies BN254 CM norm equation 4*p - t^2 = 3*y^2,
group order r = p + 1 - t, and quadratic twist order on BN254 (u = 4965661367192848881)."""

u = 4965661367192848881
p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
t = 6*u**2 + 1
r = 36*u**4 + 36*u**3 + 18*u**2 + 6*u + 1
y = 6*u**2 + 4*u + 1

assert p == 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
assert r == 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001
assert 4 * p - t * t == 3 * y * y
assert p + 1 - t == r
assert p + 1 + t == 36*u**4 + 36*u**3 + 30*u**2 + 6*u + 3

print("PASS: Exact BN254 CM norm equation 4*p - t^2 = 3*y^2 and group/twist orders verified.")
