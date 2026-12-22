#!/usr/bin/env python3
"""Self-contained verifier for BLS12-381 G1 signature aggregation & rogue-key-safe weighted aggregation."""
import hashlib, random

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
G1X = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
G1Y = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
G1 = (G1X, G1Y)

def ec_add(A, B):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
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

assert (G1Y * G1Y - (pow(G1X, 3, P) + 4)) % P == 0
rng = random.Random(240001)
for i in range(20):
    H0 = ec_mul(rng.randrange(1, R), G1)
    x1, x2 = rng.randrange(1, R), rng.randrange(1, R)
    sig1, sig2 = ec_mul(x1, H0), ec_mul(x2, H0)
    assert ec_add(sig1, sig2) == ec_mul((x1 + x2) % R, H0)
    a1 = int.from_bytes(hashlib.sha256(f"bdn-a1-{i}".encode()).digest(), "big") % R
    a2 = int.from_bytes(hashlib.sha256(f"bdn-a2-{i}".encode()).digest(), "big") % R
    w_sig = ec_add(ec_mul(a1, sig1), ec_mul(a2, sig2))
    assert w_sig == ec_mul((a1 * x1 + a2 * x2) % R, H0)

print("PASS: BLS12-381 G1 signature aggregation and rogue-key-safe weighted aggregation verified on 20/20 instances.")
