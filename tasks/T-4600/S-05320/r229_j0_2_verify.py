#!/usr/bin/env python3
"""Self-contained verifier for Curve25519 x-only Montgomery differential addition matching affine addition."""
import random

P = (1 << 255) - 19
A = 486662

def affine_add(Pt1, Pt2):
    x1, y1 = Pt1; x2, y2 = Pt2
    lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - A - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def mont_diff_add(XP, ZP, XQ, ZQ, Xm, Zm):
    da = ((XP - ZP) * (XQ + ZQ)) % P
    cb = ((XP + ZP) * (XQ - ZQ)) % P
    Xadd = (Zm * pow(da + cb, 2, P)) % P
    Zadd = (Xm * pow(da - cb, 2, P)) % P
    return Xadd, Zadd

def rand_curve_pt(rng):
    while True:
        x = rng.randrange(2, P)
        rhs = (pow(x, 3, P) + A * x * x + x) % P
        if pow(rhs, (P - 1) // 2, P) != 1:
            continue
        y = pow(rhs, (P + 3) // 8, P)
        if (y * y) % P != rhs:
            y = (y * pow(2, (P - 1) // 4, P)) % P
        if (y * y) % P == rhs:
            return (x, y)

rng = random.Random(229101)
for i in range(20):
    Pt1 = rand_curve_pt(rng)
    Pt2 = rand_curve_pt(rng)
    P_plus = affine_add(Pt1, Pt2)
    P_minus = affine_add(Pt1, (Pt2[0], (-Pt2[1]) % P))
    ZP = rng.randrange(1, P); XP = (Pt1[0] * ZP) % P
    ZQ = rng.randrange(1, P); XQ = (Pt2[0] * ZQ) % P
    Zm = rng.randrange(1, P); Xm = (P_minus[0] * Zm) % P
    Xadd, Zadd = mont_diff_add(XP, ZP, XQ, ZQ, Xm, Zm)
    x_add_mont = (Xadd * pow(Zadd, -1, P)) % P
    assert x_add_mont == P_plus[0]

print("PASS: Curve25519 x-only Montgomery differential addition matches affine addition on 20/20 point pairs.")
