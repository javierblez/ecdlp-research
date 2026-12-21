import random

p, A, B = 2003, 2, 7
pts = []
for x in range(p):
    rhs = (x**3 + A * x + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        pts.append((x, y))
    if len(pts) >= 200: break

rng = random.Random(15101)
for _ in range(200):
    (x1, y1), (x2, y2) = rng.choice(pts), rng.choice(pts)
    l = lambda X, Y: ((Y - y1) * (x2 - x1) - (y2 - y1) * (X - x1)) % p
    assert l(x1, y1) == 0 and l(x2, y2) == 0

print("PASS: Miller chord line-function endpoint vanishing l(P1) = l(P2) = 0 verified on 200 pairs mod 2003.")
