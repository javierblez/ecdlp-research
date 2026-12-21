#!/usr/bin/env python3
"""Self-contained verifier for R208_j0.1: verifies Semaev 3rd summation polynomial
f3(x1, x2, x3) = 0 for 20/20 collinear triples P + Q + R = O on secp256k1 (b=7),
plus S3 symmetry and CM equivariance f3(beta*x1, beta*x2, beta*x3) = beta*f3(x1,x2,x3)."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
B = 7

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

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1*x2*(x1 + x2) + 2*B)*x3 + (x1*x2)**2 - 4*B*(x1 + x2)) % P

G = (GX, GY)
P_pt = G
Q_pt = ec_add(G, G)
for i in range(1, 21):
    R_pt = ec_add(P_pt, Q_pt)  # -(P+Q) has same x-coordinate as P+Q
    x1, x2, x3 = P_pt[0], Q_pt[0], R_pt[0]
    assert f3(x1, x2, x3) == 0
    assert f3(x2, x1, x3) == 0
    assert f3(x2, x3, x1) == 0
    # Check CM equivariance on arbitrary off-relation triple too
    u1, u2, u3 = (x1 + i) % P, (x2 + 2*i) % P, (x3 + 3*i) % P
    assert f3((BETA*u1)%P, (BETA*u2)%P, (BETA*u3)%P) == (BETA * f3(u1, u2, u3)) % P
    P_pt = ec_add(P_pt, G)
    Q_pt = ec_add(Q_pt, ec_add(G, G))

print("PASS: Semaev f3 vanishing, S3 symmetry, and CM equivariance verified on 20/20 secp256k1 triples.")
