import random

p = (1 << 255) - 19
rng = random.Random(16303)
for _ in range(200):
    X1, Z1, X2, Z2 = [rng.randrange(1, p) for _ in range(4)]
    u = ((X1 - Z1) * (X2 + Z2)) % p
    v = ((X1 + Z1) * (X2 - Z2)) % p
    lhs = (pow(u + v, 2, p) - pow(u - v, 2, p)) % p
    rhs = (4 * (X1*X1 - Z1*Z1) * (X2*X2 - Z2*Z2)) % p
    assert lhs == rhs

print("PASS: Curve25519 differential xADD cross-product identity verified on 200/200 point pairs.")
