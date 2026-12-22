#!/usr/bin/env python3
"""Verify Semaev f_4 Sylvester resultant vanishes on 25/25 4-tuples P1+P2+P3+P4=O on secp256k1 & BLS12-381."""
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
    def neg(P): return (P[0], (-P[1]) % p)
    def f3_coeffs(x1, x2):
        a = pow(x1 - x2, 2, p)
        bb = (-2 * ((x1 + x2) * x1 * x2 + 2 * b)) % p
        c = (pow(x1 * x2, 2, p) - 4 * b * (x1 + x2)) % p
        return a, bb, c
    def res22(a1, b1, c1, a2, b2, c2):
        return (pow(a1 * c2 - a2 * c1, 2, p) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)) % p
    G = (Gx, Gy)
    P1, P2, P3 = G, add(G, G), add(add(G, G), G)
    for _ in range(25):
        P4 = neg(add(add(P1, P2), P3))
        a1, b1, c1 = f3_coeffs(P1[0], P2[0])
        a2, b2, c2 = f3_coeffs(P3[0], P4[0])
        assert res22(a1, b1, c1, a2, b2, c2) == 0
        P1, P2, P3 = P2, P3, add(P3, G)
print("PASS: Semaev f_4 Sylvester resultant vanishes on 25/25 4-tuples of secp256k1 and 25/25 of BLS12-381")
