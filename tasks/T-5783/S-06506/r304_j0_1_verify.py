#!/usr/bin/env python3
"""Verify 3-torsion kernel (0, ±sqrt(b)) and Vélu 3-isogeny E_b -> E_{-27b} on BLS12-381 (b=4, y0=2)."""
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
b = 4
def add(P, Q, b_val):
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

T = (0, 2)
assert (T[1]**2 - (T[0]**3 + b)) % p == 0
T2 = add(T, T, b)
assert T2 == (0, p - 2)
assert add(T2, T, b) is None  # Exact order 3!

# Verify Vélu 3-isogeny on 25 points of BLS12-381 G1
G = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
P = G
b_iso = (-27 * b) % p
for _ in range(25):
    x, y = P
    xp = ((pow(x, 3, p) + 4 * b) * pow(x * x, -1, p)) % p
    yp = (y * (pow(x, 3, p) - 8 * b) * pow(pow(x, 3, p), -1, p)) % p
    assert (yp * yp - (pow(xp, 3, p) + b_iso)) % p == 0
    P = add(P, G, b)
print("PASS: Exact 3-torsion kernel (0, ±2) & 25/25 Vélu 3-isogeny images verified on BLS12-381")
