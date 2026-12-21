import random

p = (1 << 255) - 19
a = p - 1  # -1 mod p
d = (-121665 * pow(121666, -1, p)) % p

def ed_add_aff(P, Q):
    x1, y1 = P; x2, y2 = Q
    dx = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + dx, -1, p)) % p
    y3 = ((y1 * y2 + x1 * x2) * pow(1 - dx, -1, p)) % p
    return (x3, y3)

# RFC 8032 Ed25519 base point B
By = (4 * pow(5, -1, p)) % p
Bx2 = ((By * By - 1) * pow(d * By * By + 1, -1, p)) % p
Bx = pow(Bx2, (p + 3) // 8, p)
if (Bx * Bx) % p != Bx2: Bx = (Bx * pow(2, (p - 1) // 4, p)) % p
if Bx & 1: Bx = p - Bx
B = (Bx, By)
assert (a * Bx * Bx + By * By) % p == (1 + d * Bx * Bx * By * By) % p

rng = random.Random(16701)
P = B
for _ in range(200):
    Z = rng.randrange(1, p)
    X, Y, T = (P[0] * Z) % p, (P[1] * Z) % p, (P[0] * P[1] * Z) % p
    assert (a * X * X + Y * Y) % p == (Z * Z + d * T * T) % p
    assert (X * Y) % p == (Z * T) % p
    P = ed_add_aff(P, B)

print("PASS: Real Ed25519 extended twisted Edwards curve equation & X*Y = Z*T verified on 200/200 points.")
