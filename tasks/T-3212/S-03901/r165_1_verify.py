import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
assert p % 4 == 3
k = (p - 3) // 4
rng = random.Random(16501)
decompressed = 0
while decompressed < 200:
    x = rng.randrange(1, p)
    a = (pow(x, 3, p) + 7) % p
    if pow(a, 2 * k + 1, p) != 1: continue
    y = pow(a, k + 1, p)
    assert (y * y) % p == a
    decompressed += 1

print("PASS: Real secp256k1 (p = 3 mod 4) square-root point decompression verified on 200/200 points.")
