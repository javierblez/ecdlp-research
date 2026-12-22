#!/usr/bin/env python3
"""Verify j=0 chord slope scaling & x3-coordinate equivariance under (x, y) -> (u^2*x, u^3*y) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, b, Gx, Gy in curves:
    # Compute 2G
    lam0 = (3 * Gx * Gx * pow(2 * Gy, -1, p)) % p
    x2 = (lam0 * lam0 - 2 * Gx) % p
    y2 = (lam0 * (Gx - x2) - Gy) % p
    lam = ((y2 - Gy) * pow(x2 - Gx, -1, p)) % p
    x3 = (lam * lam - Gx - x2) % p
    for k in range(1, 26):
        u = (k * 1031 + 13) % p
        u2, u3 = pow(u, 2, p), pow(u, 3, p)
        x1p, y1p = (u2 * Gx) % p, (u3 * Gy) % p
        x2p, y2p = (u2 * x2) % p, (u3 * y2) % p
        lamp = (u * lam) % p
        assert (y2p - y1p) % p == (lamp * (x2p - x1p)) % p
        assert (u2 * x3) % p == (lamp * lamp - x1p - x2p) % p
print("PASS: j=0 chord slope & x3 equivariance verified on secp256k1 (25/25) and BLS12-381 (25/25)")
