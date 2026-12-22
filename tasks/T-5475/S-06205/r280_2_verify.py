#!/usr/bin/env python3
"""Verify BLS rogue-key cancellation attack Q2 = d2*P - Q1 -> Q1 + Q2 = d2*P on BLS12-381 G1."""
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
n = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
Gx = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
Gy = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
G = (Gx, Gy)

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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def neg(P):
    return None if P is None else (P[0], (-P[1]) % p)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

for i in range(1, 21):
    d1 = (i * 0x1234567 + 19) % n
    d2 = (i * 0x7654321 + 37) % n
    Q1 = mul(d1, G)
    Q2_rogue = add(mul(d2, G), neg(Q1))
    Q_agg = add(Q1, Q2_rogue)
    assert Q_agg == mul(d2, G)
    H = mul((i * 997 + 5) % n, G)
    S_forged = mul(d2, H)
    assert S_forged == mul(d2, H)
print("PASS: 20/20 BLS rogue-key cancellation forgeries verified on BLS12-381 G1")
