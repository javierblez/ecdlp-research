#!/usr/bin/env python3
"""Verify 25/25 KZG degree-3 polynomial commitments & evaluation openings on BLS12-381 G1."""
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
G1 = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
      0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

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

def neg(P): return None if P is None else (P[0], (-P[1]) % p)

def mul(k, P):
    k %= r
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

tau = 0x1337CAFEBABE % r
srs = [mul(pow(tau, d, r), G1) for d in range(4)]

for i in range(1, 26):
    a0, a1, a2, a3 = (i*17+1)%r, (i*19+2)%r, (i*23+3)%r, (i*29+5)%r
    z = (i * 1009 + 7) % r
    y = (a0 + a1*z + a2*z*z + a3*pow(z, 3, r)) % r
    q0 = (a1 + a2*z + a3*z*z) % r
    q1 = (a2 + a3*z) % r
    q2 = a3
    C = add(add(mul(a0, srs[0]), mul(a1, srs[1])), add(mul(a2, srs[2]), mul(a3, srs[3])))
    W = add(add(mul(q0, srs[0]), mul(q1, srs[1])), mul(q2, srs[2]))
    assert add(C, neg(mul(y, G1))) == mul((tau - z) % r, W)
print("PASS: 25/25 KZG degree-3 polynomial commitments & openings verified on BLS12-381 G1")
