#!/usr/bin/env python3
"""Verify 25/25 chained Jacobian-Affine mixed additions match affine addition & preserve curve on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, Gx, Gy in curves:
    # Start at 2G
    lam0 = (3 * Gx * Gx * pow(2 * Gy, -1, p)) % p
    ax = (lam0 * lam0 - 2 * Gx) % p
    ay = (lam0 * (Gx - ax) - Gy) % p
    X1, Y1, Z1 = ax, ay, 1
    for _ in range(25):
        U2 = (Gx * Z1 * Z1) % p
        S2 = (Gy * pow(Z1, 3, p)) % p
        H = (U2 - X1) % p
        Rval = (S2 - Y1) % p
        H2 = (H * H) % p
        H3 = (H2 * H) % p
        X3 = (Rval * Rval - H3 - 2 * X1 * H2) % p
        Y3 = (Rval * (X1 * H2 - X3) - Y1 * H3) % p
        Z3 = (Z1 * H) % p
        assert (Y3 * Y3 - (pow(X3, 3, p) + b * pow(Z3, 6, p))) % p == 0
        # Compare against affine addition + G
        lam = ((Gy - ay) * pow(Gx - ax, -1, p)) % p
        ax3 = (lam * lam - ax - Gx) % p
        ay3 = (lam * (ax - ax3) - ay) % p
        invZ = pow(Z3, -1, p)
        assert (X3 * invZ * invZ) % p == ax3
        assert (Y3 * pow(invZ, 3, p)) % p == ay3
        X1, Y1, Z1 = X3, Y3, Z3
        ax, ay = ax3, ay3
print("PASS: 25/25 chained Jacobian-Affine mixed additions match affine addition on secp256k1 and BLS12-381")
