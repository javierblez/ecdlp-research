import random

B = 1 << 256
c = (1 << 32) + 977
p = B - c
mask = B - 1
rng = random.Random(16103)
max_yhi = 0
for _ in range(500):
    a, b = rng.randrange(p), rng.randrange(p)
    x = a * b
    x_lo, x_hi = x & mask, x >> 256
    f1 = x_lo + c * x_hi
    y_lo, y_hi = f1 & mask, f1 >> 256
    assert y_lo + B * y_hi == x_lo + c * x_hi
    assert y_hi <= c
    if y_hi > max_yhi: max_yhi = y_hi

print(f"PASS: Solinas 2-fold carry upper bound y_hi <= c verified on 500/500 512-bit secp256k1 products (max_yhi={max_yhi} <= {c}).")
