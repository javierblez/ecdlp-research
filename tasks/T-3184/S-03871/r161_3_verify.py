import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 1 << 86
mask = B - 1
rng = random.Random(16103)
for _ in range(200):
    a, b = rng.randrange(p), rng.randrange(p)
    a0, a1, a2 = a & mask, (a >> 86) & mask, a >> 172
    b0, b1, b2 = b & mask, (b >> 86) & mask, b >> 172
    assert a == a0 + a1 * B + a2 * B * B
    assert b == b0 + b1 * B + b2 * B * B
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a1 * b2 + a2 * b1
    c4 = a2 * b2
    prod = c0 + c1 * B + c2 * (B**2) + c3 * (B**3) + c4 * (B**4)
    assert prod == a * b
    assert prod % p == (a * b) % p

print("PASS: 3-limb polynomial multiplication expansion verified on 200/200 256-bit secp256k1 field elements.")
