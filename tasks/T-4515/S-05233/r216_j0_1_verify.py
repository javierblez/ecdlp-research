#!/usr/bin/env python3
"""Self-contained verifier for exact BLS12-381 CM norm, cofactor order, and k=12 cyclotomic divisibility."""

x = -0xd201000000010000
assert (x - 1) % 3 == 0
r = x**4 - x**2 + 1
t = x + 1
p_num = (x - 1)**2 * r + 3 * x
assert p_num % 3 == 0
p = p_num // 3

# Exact BLS12-381 field prime & subgroup order
P_REF = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
R_REF = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
assert p == P_REF and r == R_REF

# 1. CM norm equation: 4*p - t^2 = 3*y^2 with y = (x - 1)*(2*x^2 - 1) // 3
y_num = (x - 1) * (2 * x**2 - 1)
assert y_num % 3 == 0
y = y_num // 3
assert 4 * p - t * t == 3 * y * y
assert 4 * p_num - 3 * t * t == y_num * y_num

# 2. Group order & cofactor: p + 1 - t = h1 * r where h1 = (x - 1)^2 // 3
h1 = (x - 1)**2 // 3
assert p + 1 - t == h1 * r
assert p_num + 3 - 3 * t == (x - 1)**2 * r

# 3. Embedding degree k=12: r | (x^12 - 1) and r | (p^12 - 1)
assert x**12 - 1 == r * (x**8 + x**6 - x**2 - 1)
assert pow(p, 12, r) == 1
for k_small in (1, 2, 3, 4, 6):
    assert pow(p, k_small, r) != 1

print("PASS: Exact BLS12-381 CM norm 4*p - t^2 = 3*y^2, cofactor order h1*r, and k=12 embedding degree verified.")
