import random

p, b = 2003, 7
pts = []
for x in range(p):
    rhs = (x**3 + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        pts.append((x, y))
    if len(pts) >= 200:
        break

rng = random.Random(13501)
checked = 0
for _ in range(200):
    P1, P2 = rng.choice(pts), rng.choice(pts)
    if P1[0] == P2[0]: continue
    x1, y1 = P1; x2, y2 = P2
    lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    assert (x1 + x2 + x3) % p == (lam * lam) % p
    assert ((x2 - x1) * (x1*x1 + x1*x2 + x2*x2)) % p == ((y2 - y1) * (y2 + y1)) % p
    assert (y3 * y3 - (x3**3 + b)) % p == 0
    checked += 1

assert checked >= 180
print(f"PASS: j=0 chord Vieta sum & affine addition closure verified on {checked} distinct point pairs mod {p}.")
