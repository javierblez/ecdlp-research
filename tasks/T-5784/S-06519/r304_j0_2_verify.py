#!/usr/bin/env python3
"""Verify Vélu degree-3 isogeny E_b -> E_{-27b} is an exact group homomorphism phi(P + Q) = phi(P) + phi(Q) on BLS12-381."""
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
b = 4
b_iso = (-27 * b) % p
G = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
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

def phi(P, b_val):
    if P is None or P[0] == 0: return None
    x, y = P
    xp = ((pow(x, 3, p) + 4 * b_val) * pow(x * x, -1, p)) % p
    yp = (y * (pow(x, 3, p) - 8 * b_val) * pow(pow(x, 3, p), -1, p)) % p
    return (xp, yp)

P, Q = G, add(G, G)
for _ in range(25):
    R = add(P, Q)
    pP, pQ, pR = phi(P, b), phi(Q, b), phi(R, b)
    assert (pR[1]**2 - (pow(pR[0], 3, p) + b_iso)) % p == 0
    assert add(pP, pQ) == pR
    P, Q = Q, R
print("PASS: 25/25 Vélu degree-3 isogeny homomorphism checks phi(P + Q) = phi(P) + phi(Q) verified on BLS12-381")
