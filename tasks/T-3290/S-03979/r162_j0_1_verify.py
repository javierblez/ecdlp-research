import random

p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
d = 3  # non-square mod secp256k1 p
assert pow(d, (p - 1) // 2, p) == p - 1
exp = (p + 1) // 4

rng = random.Random(16201)
checked = 0
while checked < 200:
    x = rng.randrange(1, p)
    rhs = (pow(x, 3, p) + b) % p
    if pow(rhs, (p - 1) // 2, p) != p - 1: continue
    # d * y^2 = x^3 + b -> y^2 = (x^3 + b) / d (a square!)
    y2 = (rhs * pow(d, -1, p)) % p
    y = pow(y2, exp, p)
    assert (d * y * y) % p == rhs
    xp, yp = (d * x) % p, (d * d * y) % p
    assert (yp * yp) % p == (pow(xp, 3, p) + pow(d, 3, p) * b) % p
    checked += 1

print("PASS: Real secp256k1 quadratic-twist isomorphism d*y^2=x^3+7 <=> y'^2=x'^3+189 verified on 200/200 twist points.")
