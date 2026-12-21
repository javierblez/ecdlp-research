import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 1 << 128
mask = B - 1
rng = random.Random(16102)
for _ in range(200):
    a = rng.randrange(p)
    a0, a1 = a & mask, a >> 128
    s0, s1 = a0 * a0, a1 * a1
    cross = (a0 + a1) ** 2 - s0 - s1
    assert cross == 2 * a0 * a1
    sq = s0 + (cross << 128) + (s1 << 256)
    assert sq == a * a
    assert sq % p == (a * a) % p

print("PASS: 2-limb Karatsuba squaring & cross-term identity verified on 200/200 256-bit secp256k1 field elements.")
