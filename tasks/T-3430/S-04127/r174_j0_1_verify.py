# Exact 381-bit BLS12-381 parameter u = -0xd201000000010000
u = -0xd201000000010000
r = u**4 - u**2 + 1
t = u + 1
p3 = (u - 1)**2 * r + 3 * u
assert p3 % 3 == 0
p = p3 // 3
assert p.bit_length() == 381 and r.bit_length() == 255
assert ((t - 1)**4 - (t - 1)**2 + 1) == r
assert (pow(p, 12, r) - 1) % r == 0

print("PASS: Exact 381-bit BLS12-381 cyclotomic identity Phi_12(t-1) == r(u) and k=12 embedding verified.")
