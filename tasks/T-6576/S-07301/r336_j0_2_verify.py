import random

# Verify Jacobian weighted projective equivalence (lam^2*X, lam^3*Y, lam*Z) on 50 randomized-Z secp256k1 reps
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
b = 7
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

rng = random.Random(3362)
for _ in range(50):
    lam = rng.randrange(2, p)
    X = (Gx * lam * lam) % p
    Y = (Gy * pow(lam, 3, p)) % p
    Z = lam % p
    assert (Y * Y - (X**3 + b * pow(Z, 6, p))) % p == 0
    invZ = pow(Z, p - 2, p)
    assert (X * invZ * invZ) % p == Gx
    assert (Y * pow(invZ, 3, p)) % p == Gy
print("PASS: 50/50 randomized-Z secp256k1 Jacobian representatives verify weighted projective equivalence")
