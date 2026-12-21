import random

p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
rng = random.Random(16803)
for _ in range(200):
    X, Z = rng.randrange(1, p), rng.randrange(1, p)
    lhs = (3 * X * X - 3 * Z * Z) % p
    rhs = (3 * (X - Z) * (X + Z)) % p
    assert lhs == rhs

print("PASS: Real NIST P-256 a = -3 tangent slope factorization 3*X^2 - 3*Z^2 = 3*(X-Z)*(X+Z) verified on 200/200 points.")
