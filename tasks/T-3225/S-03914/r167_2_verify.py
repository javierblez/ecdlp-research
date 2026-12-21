import random

p = (1 << 255) - 19
d = (-121665 * pow(121666, -1, p)) % p
k2d = (2 * d) % p

def ed_add_aff(P, Q):
    x1, y1 = P; x2, y2 = Q
    dx = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + dx, -1, p)) % p
    y3 = ((y1 * y2 + x1 * x2) * pow(1 - dx, -1, p)) % p
    return (x3, y3)

def ed_add_ext(P1, P2):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 - X2)) % p
    B = ((Y1 + X1) * (Y2 + X2)) % p
    C = (T1 * k2d * T2) % p
    D = (2 * Z1 * Z2) % p
    E = (B - A) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B + A) % p
    return ((E * F) % p, (G * H) % p, (F * G) % p, (E * H) % p)

By = (4 * pow(5, -1, p)) % p
Bx2 = ((By * By - 1) * pow(d * By * By + 1, -1, p)) % p
Bx = pow(Bx2, (p + 3) // 8, p)
if (Bx * Bx) % p != Bx2: Bx = (Bx * pow(2, (p - 1) // 4, p)) % p
if Bx & 1: Bx = p - Bx
B = (Bx, By)

rng = random.Random(16702)
P = B
for _ in range(200):
    Q = ed_add_aff(P, B)
    Z1, Z2 = rng.randrange(1, p), rng.randrange(1, p)
    P1 = ((P[0]*Z1)%p, (P[1]*Z1)%p, Z1, (P[0]*P[1]*Z1)%p)
    P2 = ((Q[0]*Z2)%p, (Q[1]*Z2)%p, Z2, (Q[0]*Q[1]*Z2)%p)
    X3, Y3, Z3, T3 = ed_add_ext(P1, P2)
    invZ = pow(Z3, -1, p)
    assert ((X3 * invZ) % p, (Y3 * invZ) % p) == ed_add_aff(P, Q)
    assert (X3 * Y3) % p == (Z3 * T3) % p
    P = Q

print("PASS: Real Ed25519 HWCD 8M extended addition matched affine addition on 200/200 pairs.")
