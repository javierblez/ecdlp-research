u = -0xd201000000010000
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
t = u + 1

assert 3 * (p + 1 - t) == (u - 1)**2 * r
h1 = (u - 1)**2 // 3
assert p + 1 - t == h1 * r
assert 3 * (4 * p - t**2) == ((u - 1) * (2 * u**2 - 1))**2

print("PASS: Real BLS12-381 curve order #E(F_p) = ((u-1)^2/3)*r & CM discriminant 3*(4p-t^2) = ((u-1)(2u^2-1))^2 verified.")
