import math, random

n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
a1, b1 = 0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3
a2, b2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15

assert (a1 + b1 * lam) % n == 0
assert (a2 + b2 * lam) % n == 0
m1 = (a1 + b1 * lam) // n
m2 = (a2 + b2 * lam) // n
bound = math.isqrt(n) + 1

rng = random.Random(16602)
for _ in range(50):
    k = rng.randrange(1, n)
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -(c1 * b1 + c2 * b2)
    assert k1 + k2 * lam == k - (c1 * m1 + c2 * m2) * n
    assert (k1 + k2 * lam) % n == k
    assert abs(k1) <= bound and abs(k2) <= bound

print("PASS: GLV Babai rounding exact congruence and |k1|,|k2| <= sqrt(n) verified on 50/50 256-bit secp256k1 scalars.")
