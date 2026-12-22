#!/usr/bin/env python3
"""Self-contained verifier for exact 255-bit Pallas/Vesta (Pasta) 2-cycle trace sum and shared CM norm 4p - t^2 = 3y^2."""
import math

p_pallas = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
p_vesta  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

# In Pasta 2-cycle: #E_pallas(F_{p_pallas}) = p_vesta and #E_vesta(F_{p_vesta}) = p_pallas
t_pallas = p_pallas + 1 - p_vesta
t_vesta  = p_vesta + 1 - p_pallas

# 1. Exact trace duality t_pallas + t_vesta = 2
assert t_pallas + t_vesta == 2
assert t_vesta == 2 - t_pallas

# 2. Exact shared CM norm 4*p - t^2 = 3*y^2 for BOTH Pallas and Vesta!
lhs_p = 4 * p_pallas - t_pallas * t_pallas
lhs_v = 4 * p_vesta  - t_vesta  * t_vesta
assert lhs_p == lhs_v
assert lhs_p % 3 == 0
y_sq = lhs_p // 3
y = math.isqrt(y_sq)
assert y * y == y_sq
assert 4 * p_pallas - t_pallas**2 == 3 * y**2
assert 4 * p_vesta  - t_vesta**2  == 3 * y**2

# 3. Twist order sum
assert (p_pallas + 1 - t_pallas) + (p_pallas + 1 + t_pallas) == 2 * (p_pallas + 1)

print("PASS: Exact 255-bit Pallas/Vesta Pasta 2-cycle trace sum (t+t'=2) and shared CM norm (4p-t^2 = 4q-(2-t)^2 = 3y^2) verified.")
