import random

R_base = 1 << 255
p = R_base - 19
rng = random.Random(15701)
for _ in range(200):
    a = rng.randrange(p)
    b = rng.randrange(p)
    prod = a * b
    hi, lo = prod >> 255, prod & (R_base - 1)
    folded = 19 * hi + lo
    assert (prod - folded) == hi * p
    assert folded % p == prod % p

print("PASS: Exact Ed25519/Curve25519 2^255 - 19 pseudo-Mersenne fold verified on 200 510-bit products.")
