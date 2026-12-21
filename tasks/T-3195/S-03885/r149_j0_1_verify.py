import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (lam * lam + lam + 1) % n == 0

# Real secp256k1 short GLV lattice basis: v1 = (a1, b1), v2 = (a2, b2)
a1 = 0x3086D221A7D46BCDE86C90E49284EB15
b1 = -0xE4437ED6010E88286F547FA90ABFE4C3
a2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
b2 = 0x3086D221A7D46BCDE86C90E49284EB15
assert (a1 + b1 * lam) % n == 0
assert (a2 + b2 * lam) % n == 0
assert a1 * b2 - b1 * a2 == n

rng = random.Random(14901)
for _ in range(200):
    k = rng.randrange(1, n)
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -(c1 * b1 + c2 * b2)
    assert (k1 + k2 * lam) % n == k
    assert abs(k1) < (1 << 128) and abs(k2) < (1 << 128)

print("PASS: Real secp256k1 GLV Babai lattice decomposition (|k1|,|k2| < 2^128) verified on 200/200 256-bit scalars.")
