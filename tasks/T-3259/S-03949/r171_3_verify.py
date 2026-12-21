import random

p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
a = p - 3
b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
d0 = (4 * pow(a, 3, p) + 27 * b * b) % p
j0 = (1728 * 4 * pow(a, 3, p) * pow(d0, -1, p)) % p

rng = random.Random(17103)
for _ in range(200):
    u = rng.randrange(1, p)
    ap, bp = (pow(u, 4, p) * a) % p, (pow(u, 6, p) * b) % p
    dp = (4 * pow(ap, 3, p) + 27 * bp * bp) % p
    assert (1728 * 4 * pow(ap, 3, p) * d0) % p == (1728 * 4 * pow(a, 3, p) * dp) % p
    assert (1728 * 4 * pow(ap, 3, p) * pow(dp, -1, p)) % p == j0

print("PASS: Weight-0 j-invariant invariance verified on 200/200 real NIST P-256 scalings.")
