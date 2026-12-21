#!/usr/bin/env python3
"""Self-contained verifier for R207_j0.1: verifies the canonical degree-3 Velu isogeny
phi: E(y^2 = x^3 + 7) -> E'(Y^2 = X^3 - 189) and dual phi_hat(phi(P)) = [3]P (up to
isomorphism) on 20/20 secp256k1 points."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
B = 7
B_ISO = (-27 * B) % P

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)

def velu3(pt, b):
    x, y = pt
    x3 = pow(x, 3, P)
    X = ((x3 + 4 * b) * pow(x * x, -1, P)) % P
    Y = (y * (x3 - 8 * b) * pow(x3, -1, P)) % P
    return (X, Y)

cur = (GX, GY)
for i in range(1, 21):
    Q = velu3(cur, B)
    assert (Q[1] * Q[1] - pow(Q[0], 3, P) - B_ISO) % P == 0
    # Apply dual 3-isogeny from E' to E'' (b'' = 729*B), then divide (X, Y) by (3^2, 3^3) to land on E!
    R = velu3(Q, B_ISO)
    inv9 = pow(9, -1, P); inv27 = pow(27, -1, P)
    R_on_E = ((R[0] * inv9) % P, (R[1] * inv27) % P)
    triple = ec_add(ec_add(cur, cur), cur)
    # Dual composition is [±3]P (here [-3]P or [3]P depending on sign choice)
    assert R_on_E == triple or R_on_E == (triple[0], (-triple[1]) % P)
    cur = ec_add(cur, (GX, GY))

print("PASS: Canonical degree-3 Velu isogeny & dual phi_hat(phi(P))=[±3]P verified on 20/20 secp256k1 points.")
