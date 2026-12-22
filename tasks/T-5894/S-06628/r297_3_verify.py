#!/usr/bin/env python3
"""Verify 50/50 Okeya-Sakurai y-coordinate recoveries on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, x0, y0 in curves:
    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0: return None
            lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    G = (x0, y0)
    R0 = add(G, G)
    inv_2y0 = pow(2 * y0, -1, p)
    for _ in range(25):
        R1 = add(R0, G)
        x1, y1 = R0
        x2 = R1[0]
        y1_rec = ((x0 * x1 * (x0 + x1) + 2 * b - x2 * pow(x1 - x0, 2, p)) * inv_2y0) % p
        assert y1_rec == y1
        R0 = R1
print("PASS: 50/50 Okeya-Sakurai y-coordinate recoveries verified on secp256k1 (25/25) and BLS12-381 (25/25)")
