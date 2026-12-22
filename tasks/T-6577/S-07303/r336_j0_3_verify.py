import random

# Verify Jacobian GLV mu_3 endomorphism (X, Y, Z) -> (w*X, Y, Z) on secp256k1 and BLS12-381 G1
# 1. secp256k1
p1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
b1 = 7
w1 = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
assert pow(w1, 3, p1) == 1

rng = random.Random(3363)
for _ in range(25):
    z = rng.randrange(2, p1)
    X, Y, Z = (Gx * z * z % p1, Gy * pow(z, 3, p1) % p1, z)
    assert (Y * Y - (pow(w1 * X % p1, 3, p1) + b1 * pow(Z, 6, p1))) % p1 == 0

# 2. BLS12-381 G1
u = -0xd201000000010000
r_bls = u**4 - u**2 + 1
p2 = ((u - 1)**2 * r_bls) // 3 + u
b2 = 4
w2 = pow(2, (p2 - 1) // 3, p2)
assert w2 != 1 and pow(w2, 3, p2) == 1
Bx = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
By = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
for _ in range(25):
    z = rng.randrange(2, p2)
    X, Y, Z = (Bx * z * z % p2, By * pow(z, 3, p2) % p2, z)
    assert (Y * Y - (pow(w2 * X % p2, 3, p2) + b2 * pow(Z, 6, p2))) % p2 == 0
print("PASS: 50/50 randomized-Z Jacobian points on secp256k1 & BLS12-381 G1 verify (w*X, Y, Z) GLV endomorphism")
