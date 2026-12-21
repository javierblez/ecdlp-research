# Real Ed25519 curve: -x^2 + y^2 = 1 + d*x^2*y^2 mod p = 2^255 - 19
p = (1 << 255) - 19
a = p - 1  # -1 mod p
d = (-121665 * pow(121666, -1, p)) % p
# Standard Ed25519 base point B: y = 4/5 mod p, x positive (even)
By = (4 * pow(5, -1, p)) % p
# x^2 = (y^2 - 1) / (d*y^2 + 1)
x2 = ((By * By - 1) * pow(d * By * By + 1, -1, p)) % p
# p = 5 mod 8 -> sqrt via pow(x2, (p+3)//8, p)
Bx = pow(x2, (p + 3) // 8, p)
if (Bx * Bx - x2) % p != 0:
    Bx = (Bx * pow(2, (p - 1) // 4, p)) % p
if Bx & 1:
    Bx = p - Bx
assert (a * Bx * Bx + By * By - 1 - d * Bx * Bx * By * By) % p == 0

def ed_add(P, Q):
    x1, y1 = P; x2, y2 = Q
    dxxyy = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + dxxyy, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(1 - dxxyy, -1, p)) % p
    return (x3, y3)

B = (Bx, By)
P = B
for _ in range(200):
    x, y = P
    ax2_y2 = (a * x * x + y * y) % p
    dx2y2 = (d * x * x * y * y) % p
    # d-free doubling denominators!
    assert (1 + dx2y2) % p == ax2_y2
    assert (1 - dx2y2) % p == (2 - ax2_y2) % p
    # Verify d-free doubling matches unified addition ed_add(P, P)
    x2_dfree = ((2 * x * y) * pow(ax2_y2, -1, p)) % p
    y2_dfree = ((y * y - a * x * x) * pow(2 - ax2_y2, -1, p)) % p
    assert (x2_dfree, y2_dfree) == ed_add(P, P)
    P = ed_add(P, B)

print("PASS: Real Ed25519 d-free Bernstein-Lange doubling identity verified on 200/200 curve points.")
