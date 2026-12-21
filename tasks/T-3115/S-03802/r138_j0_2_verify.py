import random

rng = random.Random(13802)
for _ in range(200):
    u = rng.randint(-10**9, 10**9)
    v = rng.randint(-10**9, 10**9)
    assert 4 * (u*u - u*v + v*v) == (2*u - v)**2 + 3 * v*v

print("PASS: Exact Eisenstein-to-Loeschian identity 4*(u^2 - u*v + v^2) = (2*u - v)^2 + 3*v^2 verified on 200 pairs.")
