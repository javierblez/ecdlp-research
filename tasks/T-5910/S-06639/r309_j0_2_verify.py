#!/usr/bin/env python3
"""Verify j=0 CM characteristic polynomial phi^2(P) + phi(P) + P = O and phi^3(P) = P on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
     0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab,
     0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001,
     0x1a0111ea397fe699ec02408663d4de85aa0d857d89759ad4897d29650fb85f9b409427eb4f49fffd8bfd00000000aaac,
     0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1),
]
for name, p, n, beta, Gx, Gy in curves:
    assert (beta * beta + beta + 1) % p == 0
    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0: return None
            s = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
        else:
            s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (s * s - x1 - x2) % p
        return (x3, (s * (x1 - x3) - y1) % p)
    phi = lambda P: ((beta * P[0]) % p, P[1])
    P = (Gx, Gy)
    for _ in range(25):
        PhiP = phi(P)
        Phi2P = phi(PhiP)
        assert add(add(Phi2P, PhiP), P) is None
        assert phi(Phi2P) == P
        P = add(P, (Gx, Gy))
print("PASS: CM characteristic polynomial phi^2(P)+phi(P)+P = O & phi^3(P) = P verified on secp256k1 (25/25) and BLS12-381 (25/25)")
