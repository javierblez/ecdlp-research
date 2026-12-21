import random

p, a, b = 2003, 2, 7
def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 + ((x1 * x2 - a)**2 - 4 * b * (x1 + x2))) % p

rng = random.Random(15601)
for _ in range(200):
    x1, x2, x3 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
    v = f3(x1, x2, x3)
    for perm in [(x1, x3, x2), (x2, x1, x3), (x2, x3, x1), (x3, x1, x2), (x3, x2, x1)]:
        assert f3(*perm) == v

print("PASS: General short-Weierstrass Semaev f_3 full S_3 symmetry verified on 200 triples mod 2003.")
