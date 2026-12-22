#!/usr/bin/env python3
"""Verify universal j=0 3-isogeny phi: E_b -> E_{-27*b} on 50 points across secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, Gx, Gy in curves:
    def add(P, Q):
        x1, y1 = P; x2, y2 = Q
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p if x1 == x2 else ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    G = (Gx, Gy); P = G
    for _ in range(25):
        x, y = P
        x3 = pow(x, 3, p)
        X = ((x3 + 4 * b) * pow(x * x, -1, p)) % p
        Y = (y * (x3 - 8 * b) * pow(x3, -1, p)) % p
        assert (Y * Y) % p == (pow(X, 3, p) - 27 * b) % p
        P = add(P, G)
print("PASS: 50/50 universal j=0 3-isogeny images phi: E_b -> E_{-27*b} verified on secp256k1 & BLS12-381")
