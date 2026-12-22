#!/usr/bin/env python3
"""Verify exact BLS12-381 order 3*(p + 1 - t) = (u - 1)^2 * r and D = -3 CM norm equation."""
u = -0xd201000000010000
r = u**4 - u**2 + 1
t = u + 1
num = (u - 1)**2 * r + 3 * u
assert num % 3 == 0
p = num // 3
assert p == 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
assert r == 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
assert 3 * (p + 1 - t) == (u - 1)**2 * r
assert 3 * (4 * p - t**2) == ((u - 1) * (2 * u**2 - 1))**2
print("PASS: Exact BLS12-381 order & D = -3 CM norm equation verified")
