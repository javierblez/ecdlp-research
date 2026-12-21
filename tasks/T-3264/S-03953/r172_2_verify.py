import random

rng = random.Random(17202)
for _ in range(200):
    n = rng.randrange(1 << 20, 1 << 40)
    b = rng.randrange(1, int(n**0.5) * 4 + 2)
    g = (n + b - 1) // b
    assert b * g >= n
    assert (b + g) ** 2 >= 4 * n

print("PASS: BSGS space-time tradeoff AM-GM lower bound (b + g)^2 >= 4*n verified across 200/200 tradeoffs.")
