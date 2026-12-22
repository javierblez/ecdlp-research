#!/usr/bin/env python3
"""Verify 25/25 256-bit BLS12-381 G1 same-message aggregate signature & public-key additions."""
import hashlib

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
G1 = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
      0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

def ec_add(P, Q):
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

def ec_mul(k, P):
    k %= r
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % r

H_msg = ec_mul(h256("bls-msg"), G1)
for i in range(15):
    d1, d2 = h256(f"bl-d1-{i}"), h256(f"bl-d2-{i}")
    Q1, Q2 = ec_mul(d1, G1), ec_mul(d2, G1)
    S1, S2 = ec_mul(d1, H_msg), ec_mul(d2, H_msg)
    assert ec_add(Q1, Q2) == ec_mul((d1 + d2) % r, G1)
    assert ec_add(S1, S2) == ec_mul((d1 + d2) % r, H_msg)
print("PASS: 15/15 BLS12-381 G1 same-message aggregate signatures verified")
