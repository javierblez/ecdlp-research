import random

# Real secp256k1 GLV short basis vectors in Z[omega]
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
a1, b1 = 0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3
a2, b2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15

for a, b in [(a1, b1), (a2, b2)]:
    assert 4 * (a*a - a*b + b*b) == (2*a - b)**2 + 3 * b*b
    assert a*a - a*b + b*b > 0

rng = random.Random(16601)
for _ in range(30):
    a = rng.randrange(-10**30, 10**30)
    b = rng.randrange(-10**30, 10**30)
    assert 4 * (a*a - a*b + b*b) == (2*a - b)**2 + 3 * b*b
    if a != 0 or b != 0:
        assert a*a - a*b + b*b > 0

print("PASS: Eisenstein quadratic norm identity 4*(a^2-ab+b^2)==(2a-b)^2+3b^2 verified on secp256k1 GLV basis and 30/30 random Z[omega] vectors.")
