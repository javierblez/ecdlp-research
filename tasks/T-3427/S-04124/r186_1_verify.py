import random

# Real Ed25519 twisted Edwards curve: -x^2 + y^2 = 1 + d*x^2*y^2 mod (2^255 - 19)
p = (1 << 255) - 19
d = (-121665 * pow(121666, -1, p)) % p
By = (4 * pow(5, -1, p)) % p
Bx2 = ((By * By - 1) * pow(d * By * By + 1, -1, p)) % p
Bx = pow(Bx2, (p + 3) // 8, p)
if (Bx * Bx - Bx2) % p != 0:
    Bx = (Bx * pow(2, (p - 1) // 4, p)) % p
if Bx % 2 != 0:
    Bx = p - Bx
B = (Bx, By)
assert (-Bx*Bx + By*By - (1 + d*Bx*Bx*By*By)) % p == 0

def ed_add(P, Q):
    x1, y1 = P; x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    assert (1 + t) % p != 0 and (1 - t) % p != 0
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + t, -1, p)) % p
    y3 = ((y1 * y2 + x1 * x2) * pow(1 - t, -1, p)) % p
    return (x3, y3)

def ed_mul(k, P):
    R = (0, 1); Q = P
    while k > 0:
        if k & 1: R = ed_add(R, Q)
        Q = ed_add(Q, Q); k >>= 1
    return R

rng = random.Random(18601)
for _ in range(25):
    a = rng.randrange(1, 1 << 250)
    b = rng.randrange(1, 1 << 250)
    P = ed_mul(a, B); Q = ed_mul(b, B)
    assert ed_add(P, Q) == ed_mul(a + b, B)

print("PASS: Real Ed25519 complete twisted Edwards addition law and non-vanishing denominators verified on 25/25 250-bit scalar pairs.")
