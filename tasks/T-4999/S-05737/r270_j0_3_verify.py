#!/usr/bin/env python3
"""Verify CM [omega] equivariance of j=0 tripling on secp256k1 and BLS12-381."""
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

def verify_cm(name, p, b, G, omega):
    assert pow(omega, 3, p) == 1 and omega != 1
    for k in range(1, 21):
        P = ec_mul(k, G, p)
        x, y = P
        oP = (omega * x % p, y)
        P3 = ec_mul(3, P, p)
        oP3 = ec_mul(3, oP, p)
        num = lambda u: (pow((pow(u, 3, p) + 4 * b) % p, 3, p) - 108 * b * pow(u, 6, p)) % p
        den = lambda u: (9 * u * u % p) * pow((pow(u, 3, p) + 4 * b) % p, 2, p) % p
        assert num(omega * x % p) == num(x), f"{name} num not invariant"
        assert (omega * den(omega * x % p)) % p == den(x), f"{name} den scaling mismatch"
        assert oP3[0] == (omega * P3[0]) % p, f"{name} x(3[omega]P) != omega*x(3P)"
    return 20

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G_secp = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
          0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
G_bls = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
         0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
beta_bls = pow(2, (p_bls - 1) // 3, p_bls)

c1 = verify_cm("secp256k1", p_secp, 7, G_secp, beta_secp)
c2 = verify_cm("BLS12-381", p_bls, 4, G_bls, beta_bls)
print(f"PASS: CM [omega] tripling equivariance verified on secp256k1 ({c1}/20) and BLS12-381 ({c2}/20)")
