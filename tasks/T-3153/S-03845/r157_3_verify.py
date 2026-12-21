p = (1 << 255) - 19
a = p - 1
d = (-121665 * pow(121666, -1, p)) % p
A_mont = 486662
By = (4 * pow(5, -1, p)) % p
x2 = ((By * By - 1) * pow(d * By * By + 1, -1, p)) % p
Bx = pow(x2, (p + 3) // 8, p)
if (Bx * Bx - x2) % p != 0:
    Bx = (Bx * pow(2, (p - 1) // 4, p)) % p
if Bx & 1:
    Bx = p - Bx

def ed_add(P, Q):
    x1, y1 = P; x2, y2 = Q
    dxxyy = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + dxxyy, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(1 - dxxyy, -1, p)) % p
    return (x3, y3)

# Scaling factor sqrt(-(A + 2)) = sqrt(-486664) mod p for v-coordinate
c_sq = (-486664) % p
c_sc = pow(c_sq, (p + 3) // 8, p)
if (c_sc * c_sc - c_sq) % p != 0:
    c_sc = (c_sc * pow(2, (p - 1) // 4, p)) % p
assert (c_sc * c_sc) % p == c_sq

B = (Bx, By)
P = B
for _ in range(200):
    x, y = P
    u = ((1 + y) * pow(1 - y, -1, p)) % p
    v = (c_sc * u * pow(x, -1, p)) % p
    # Verify (u, v) lies on Curve25519: v^2 = u^3 + 486662*u^2 + u!
    assert (v * v - (pow(u, 3, p) + A_mont * u * u + u)) % p == 0
    # Verify inverse map y = (u - 1)/(u + 1)
    assert ((u - 1) * pow(u + 1, -1, p)) % p == y
    P = ed_add(P, B)

print("PASS: Exact Ed25519 <-> Curve25519 birational equivalence verified on 200/200 real points.")
