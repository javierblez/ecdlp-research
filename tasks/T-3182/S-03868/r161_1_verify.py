import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 1 << 128
mask = B - 1
rng = random.Random(16101)
for _ in range(200):
    a, b = rng.randrange(p), rng.randrange(p)
    a0, a1 = a & mask, a >> 128
    b0, b1 = b & mask, b >> 128
    z0 = a0 * b0
    z2 = a1 * b1
    z1 = (a0 + a1) * (b0 + b1) - z0 - z2
    prod = z0 + (z1 << 128) + (z2 << 256)
    assert prod == a * b
    assert prod % p == (a * b) % p

print("PASS: 2-limb Karatsuba multiplication verified on 200/200 256-bit secp256k1 field elements.")
