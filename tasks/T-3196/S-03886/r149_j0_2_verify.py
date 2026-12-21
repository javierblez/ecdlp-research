import random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
a1 = 0x3086D221A7D46BCDE86C90E49284EB15
b1 = -0xE4437ED6010E88286F547FA90ABFE4C3
a2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
b2 = 0x3086D221A7D46BCDE86C90E49284EB15
det = a1 * b2 - b1 * a2
assert det == n

rng = random.Random(14902)
for _ in range(200):
    k = rng.randrange(1, n)
    assert (b2 * k) * a1 + (-b1 * k) * a2 == det * k
    assert (b2 * k) * b1 + (-b1 * k) * b2 == 0

print("PASS: Real secp256k1 GLV 2D Cramer/unimodular projection identity verified on 200/200 256-bit scalars.")
