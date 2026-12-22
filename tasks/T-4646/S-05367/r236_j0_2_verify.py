#!/usr/bin/env python3
"""Self-contained verifier for j=0 sparse Miller tangent line evaluation (l_TT(T)=0, l_TT(-2T)=0, sparse constant yT^2-3b) on BLS12-381 G1."""
import random

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
G1X = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
G1Y = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
G1 = (G1X, G1Y)
B = 4

def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    k %= R
    Acc = None; T = Q
    while k:
        if k & 1: Acc = ec_add(Acc, T)
        T = ec_add(T, T)
        k >>= 1
    return Acc

def l_tangent(T, Pt):
    xT, yT = T; xP, yP = Pt
    return (2 * yT * (yP - yT) - 3 * xT * xT * (xP - xT)) % P

def l_sparse(T, Pt):
    xT, yT = T; xP, yP = Pt
    return (2 * yT * yP - 3 * xT * xT * xP + (yT * yT - 3 * B)) % P

rng = random.Random(236101)
for i in range(20):
    T = ec_mul(rng.randrange(1, R), G1)
    Pt = ec_mul(rng.randrange(1, R), G1)
    T2 = ec_add(T, T)
    negT2 = (T2[0], (-T2[1]) % P)
    # 1. Exact agreement between tangent form and sparse j=0 form
    assert l_tangent(T, Pt) == l_sparse(T, Pt)
    # 2. Exact divisor zeros: l_TT vanishes at T (order 2) and -2T (order 1)
    assert l_sparse(T, T) == 0
    assert l_sparse(T, negT2) == 0

print("PASS: j=0 sparse Miller tangent line evaluation (l_TT(T)=0, l_TT(-2T)=0, sparse constant yT^2-3b) verified on 20/20 BLS12-381 G1 points.")
