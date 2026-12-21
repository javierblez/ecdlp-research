import random

p = (1 << 255) - 19
A = 486662
a24 = (A + 2) // 4

rng = random.Random(16302)
for _ in range(200):
    X, Z = rng.randrange(1, p), rng.randrange(1, p)
    assert ((X + Z)**2 - (X - Z)**2) % p == (4 * X * Z) % p
    assert (((X + Z)**2) * ((X - Z)**2)) % p == pow(X*X - Z*Z, 2, p)
    # Also verify xDBL matches affine doubling x-coord on Curve25519
    x = (X * pow(Z, -1, p)) % p
    num_aff = pow(x*x - 1, 2, p)
    den_aff = (4 * x * (x*x + A * x + 1)) % p
    x2_aff = (num_aff * pow(den_aff, -1, p)) % p
    AA, BB = pow(X + Z, 2, p), pow(X - Z, 2, p)
    C = (AA - BB) % p
    X2 = (AA * BB) % p
    Z2 = (C * (BB + a24 * C)) % p
    assert (X2 * pow(Z2, -1, p)) % p == x2_aff

print("PASS: Real Curve25519 projective xDBL algebraic identities & affine equivalence verified on 200/200 points.")
