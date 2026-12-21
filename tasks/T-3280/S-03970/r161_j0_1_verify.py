import random

B = 1 << 256
c = (1 << 32) + 977
p = B - c
mask = B - 1
assert p == 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

rng = random.Random(16101)
for _ in range(200):
    a, b = rng.randrange(p), rng.randrange(p)
    x = a * b
    x_lo, x_hi = x & mask, x >> 256
    fold1 = x_lo + c * x_hi
    assert x - fold1 == p * x_hi
    assert fold1 % p == x % p

print("PASS: Real secp256k1 pseudo-Mersenne 1-fold congruence x - (x_lo + c*x_hi) = p*x_hi verified on 200 512-bit products.")
