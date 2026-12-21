import random

B = 1 << 256
c = (1 << 32) + 977
p = B - c
mask = B - 1

rng = random.Random(16102)
for _ in range(500):
    a, b = rng.randrange(p), rng.randrange(p)
    x = a * b
    x_lo, x_hi = x & mask, x >> 256
    f1 = x_lo + c * x_hi
    y_lo, y_hi = f1 & mask, f1 >> 256
    f2 = y_lo + c * y_hi
    assert x - f2 == p * (x_hi + y_hi)
    assert f2 < 2 * p
    red = f2 - p if f2 >= p else f2
    assert red == x % p

print("PASS: Real secp256k1 2-fold Solinas reduction (<= 1 final sub) verified on 500/500 512-bit products.")
