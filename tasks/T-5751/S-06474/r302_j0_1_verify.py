#!/usr/bin/env python3
"""Verify Jacobian-Affine mixed addition difference scaling H = (x2 - x1)*Z1^2 and R = (y2 - y1)*Z1^3 on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, Gx, Gy in curves:
    lam0 = (3 * Gx * Gx * pow(2 * Gy, -1, p)) % p
    x2 = (lam0 * lam0 - 2 * Gx) % p
    y2 = (lam0 * (Gx - x2) - Gy) % p
    for i in range(1, 26):
        Z1 = (i * 1009 + 3) % p
        X1, Y1 = (Gx * pow(Z1, 2, p)) % p, (Gy * pow(Z1, 3, p)) % p
        U2, S2 = (x2 * pow(Z1, 2, p)) % p, (y2 * pow(Z1, 3, p)) % p
        assert (U2 - X1) % p == ((x2 - Gx) * pow(Z1, 2, p)) % p
        assert (S2 - Y1) % p == ((y2 - Gy) * pow(Z1, 3, p)) % p
print("PASS: Jacobian-Affine mixed-addition difference scaling verified on secp256k1 (25/25) and BLS12-381 (25/25)")
