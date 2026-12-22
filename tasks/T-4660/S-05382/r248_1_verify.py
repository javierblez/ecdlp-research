#!/usr/bin/env python3
"""Self-contained verifier for KZG polynomial commitment evaluation & randomized batch opening on BLS12-381 G1."""
import random

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
G1X = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
G1Y = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
G1 = (G1X, G1Y)

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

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

rng = random.Random(248001)
s = rng.randrange(1, R)  # trusted setup toxic waste
SRS = [ec_mul(pow(s, j, R), G1) for j in range(3)]

for i in range(20):
    a0, a1, a2 = [rng.randrange(1, R) for _ in range(3)]
    b0, b1, b2 = [rng.randrange(1, R) for _ in range(3)]
    z = rng.randrange(1, R)
    C1 = ec_add(ec_mul(a0, SRS[0]), ec_add(ec_mul(a1, SRS[1]), ec_mul(a2, SRS[2])))
    C2 = ec_add(ec_mul(b0, SRS[0]), ec_add(ec_mul(b1, SRS[1]), ec_mul(b2, SRS[2])))
    y1 = (a0 + a1 * z + a2 * z * z) % R
    y2 = (b0 + b1 * z + b2 * z * z) % R
    q1_s = (a1 + a2 * (s + z)) % R
    q2_s = (b1 + b2 * (s + z)) % R
    W1 = ec_mul((s - z) % R, ec_mul(q1_s, G1))
    W2 = ec_mul((s - z) % R, ec_mul(q2_s, G1))
    assert ec_add(C1, ec_neg(ec_mul(y1, G1))) == W1
    assert ec_add(C2, ec_neg(ec_mul(y2, G1))) == W2
    t = rng.randrange(1, R)
    lhs = ec_add(ec_add(C1, ec_mul(t, C2)), ec_neg(ec_mul((y1 + t * y2) % R, G1)))
    assert lhs == ec_add(W1, ec_mul(t, W2))

print("PASS: KZG polynomial evaluation and randomized 2-proof batch opening verified on 20/20 BLS12-381 G1 instances.")
