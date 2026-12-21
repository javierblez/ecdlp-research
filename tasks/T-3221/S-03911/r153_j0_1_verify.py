u = -0xd201000000010000
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

assert r == u**4 - u**2 + 1
assert 3 * p == (u - 1)**2 * r + 3 * u
assert 3 * (p - u) == (u - 1)**2 * r
assert p % r == u % r
assert (pow(p, 4, r) - pow(p, 2, r) + 1) % r == 0

print("PASS: Real BLS12-381 G2 Frobenius eigenvalue p == u (mod r) & 3*(p-u) = (u-1)^2*r verified.")
