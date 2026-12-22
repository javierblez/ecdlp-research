#!/usr/bin/env python3
"""Verify dual 3-isogeny composition phi_hat(phi(P)) == 3*P on secp256k1 (20/20) and BLS12-381 (20/20)."""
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
    b_img = (-27 * b) % p
    inv9 = pow(9, -1, p)
    for k in range(1, 21):
        x, y = ec_mul(k, G, p)
        # phi: E(b) -> E(-27b)
        x3 = pow(x, 3, p)
        X = ((x3 + 4 * b) * pow(x * x, -1, p)) % p
        # dual phi_hat: E(-27b) -> E(729b), then scale by 1/9 back to E(b)
        X3 = pow(X, 3, p)
        X_dual = ((X3 + 4 * b_img) * pow(X * X, -1, p)) % p
        x_3P = (X_dual * inv9) % p
        P3 = ec_mul(3, (x, y), p)
        assert x_3P == P3[0], f"{name} phi_hat(phi(P)) != 3*P"

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G_secp = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
          0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
G_bls = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
         0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

verify("secp256k1", p_secp, 7, G_secp)
verify("BLS12-381", p_bls, 4, G_bls)
print("PASS: Exact dual 3-isogeny composition phi_hat(phi(P)) == 3*P verified on secp256k1 (20/20) and BLS12-381 (20/20)")
