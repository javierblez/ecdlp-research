#!/usr/bin/env python3
"""Verify full j=0 Jacobian 3M+4S doubling (libsecp256k1/blst) preserves curve & matches affine doubling on secp256k1 & BLS12-381."""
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
        M = (3 * X * X) % p
        S = (4 * X * Y * Y) % p
        X3 = (M * M - 2 * S) % p
        Y3 = (M * (S - X3) - 8 * pow(Y, 4, p)) % p
        Z3 = (2 * Y * Z) % p
        assert (Y3 * Y3 - (pow(X3, 3, p) + b * pow(Z3, 6, p))) % p == 0
        # Compare against affine doubling
        lam = (3 * ax * ax * pow(2 * ay, -1, p)) % p
        ax3 = (lam * lam - 2 * ax) % p
        ay3 = (lam * (ax - ax3) - ay) % p
        invZ = pow(Z3, -1, p)
        assert (X3 * pow(invZ, 2, p)) % p == ax3
        assert (Y3 * pow(invZ, 3, p)) % p == ay3
        X, Y, Z = X3, Y3, Z3
        ax, ay = ax3, ay3
print("PASS: Full j=0 Jacobian 3M+4S doubling matches affine doubling for 25/25 chained doublings on secp256k1 and BLS12-381")
