#!/usr/bin/env python3
"""Verify 25/25 chained Renes-Costello-Batina (2016) complete j=0 projective doublings match affine doubling on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, Gx, Gy in curves:
    X, Y, Z = Gx, Gy, 1
    ax, ay = Gx, Gy
    for _ in range(25):
        Y2 = (Y * Y) % p
        Z2 = (Z * Z) % p
        X3 = (2 * X * Y * (Y2 - 9 * b * Z2)) % p
        Y3 = (Y2 * Y2 + 18 * b * Y2 * Z2 - 27 * b * b * Z2 * Z2) % p
        Z3 = (8 * Y2 * Y * Z) % p
        assert (Y3 * Y3 * Z3 - (pow(X3, 3, p) + b * pow(Z3, 3, p))) % p == 0
        # Compare against affine doubling
        lam = (3 * ax * ax * pow(2 * ay, -1, p)) % p
        ax3 = (lam * lam - 2 * ax) % p
        ay3 = (lam * (ax - ax3) - ay) % p
        invZ = pow(Z3, -1, p)
        assert (X3 * invZ) % p == ax3 and (Y3 * invZ) % p == ay3
        X, Y, Z = X3, Y3, Z3
        ax, ay = ax3, ay3
print("PASS: 25/25 chained Renes-Costello-Batina complete j=0 doublings verified on secp256k1 and BLS12-381")
