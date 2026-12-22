#!/usr/bin/env python3
"""Verify elementary-symmetric Semaev f_3(x1,x2,x3) == e2^2 - 4*e1*(e3+b) == 0 on secp256k1 & BLS12-381."""
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def verify(name, p, b, G):
    for k in range(1, 26):
        P1 = ec_mul(k, G, p)
        P2 = ec_mul(k + 7, G, p)
        P3 = ec_add(P1, P2, p)
        x1, x2, x3 = P1[0], P2[0], P3[0]
        f3_exp = ((x1 - x2) ** 2 * x3 ** 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 + ((x1 * x2) ** 2 - 4 * b * (x1 + x2))) % p
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
        e3 = (x1 * x2 * x3) % p
        f3_sym = (e2 * e2 - 4 * e1 * (e3 + b)) % p
        assert f3_exp == f3_sym == 0, f"{name} Semaev f3 != 0"

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G_secp = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
          0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
G_bls = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
         0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

verify("secp256k1", p_secp, 7, G_secp)
verify("BLS12-381", p_bls, 4, G_bls)
print("PASS: Semaev f_3(x1,x2,x3) == e2^2 - 4*e1*(e3+b) == 0 verified on secp256k1 (25/25) and BLS12-381 (25/25)")
