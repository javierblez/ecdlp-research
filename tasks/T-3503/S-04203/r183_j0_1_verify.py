#!/usr/bin/env python3
"""Self-contained verifier for R183_j0.1: verifies the degree-3 Velu isogeny
phi: (y^2 = x^3 + 7) -> (y'^2 = x'^3 - 189) on 20/20 256-bit secp256k1 points
and checks dual composition phi_hat(phi(P)) == 3*P (via isomorphism (x/9, y/27))."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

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
    inv_x2 = pow((x * x) % P, -1, P)
    inv_x3 = (inv_x2 * pow(x, -1, P)) % P
    x3 = pow(x, 3, P)
    xp = ((x3 + 4 * b) * inv_x2) % P
    yp = (y * (x3 - 8 * b) * inv_x3) % P
    return (xp, yp)

inv9 = pow(9, -1, P)
inv27 = pow(27, -1, P)
cur = (GX, GY)
for i in range(1, 21):
    Q1 = velu3(cur, B)
    assert (Q1[1]**2 - Q1[0]**3 - (-27 * B)) % P == 0
    Q2 = velu3(Q1, (-27 * B) % P)
    # Pull back via isomorphism (x/9, y/27) -> must equal -3*cur or +3*cur (specifically [-3]*cur or [3]*cur)
    back = ((Q2[0] * inv9) % P, (Q2[1] * inv27) % P)
    three_cur = ec_add(ec_add(cur, cur), cur)
    neg_three_cur = (three_cur[0], (-three_cur[1]) % P)
    assert back in (three_cur, neg_three_cur), f"dual failed at {i}"
    cur = ec_add(cur, (GX, GY))

print("PASS: Degree-3 Velu isogeny & dual composition phi_hat(phi(P))=+/-3*P verified on 20/20 secp256k1 points.")
