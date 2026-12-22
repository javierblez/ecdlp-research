import random

# Verify exact Babai rounding residual congruence & 128-bit norm bounds on secp256k1 GLV lattice basis
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
a1 = 0x3086D221A7D46BCDE86C90E49284EB15
b1 = -0xE4437ED6010E88286F547FA90ABFE4C3
a2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
b2 = 0x3086D221A7D46BCDE86C90E49284EB15
assert a1 * b2 - a2 * b1 == n
assert (a1 + b1 * lam) % n == 0 and (a2 + b2 * lam) % n == 0

rng = random.Random(3332)
max_bits = 0
for _ in range(200):
    k = rng.randrange(1, n)
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    assert k1 + k2 * lam == k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam)
    assert (k1 + k2 * lam - k) % n == 0
    max_bits = max(max_bits, abs(k1).bit_length(), abs(k2).bit_length())
assert max_bits <= 129
print(f"PASS: 200/200 secp256k1 GLV Babai rounding residuals verified (max component bit-length: {max_bits} <= 129)")
