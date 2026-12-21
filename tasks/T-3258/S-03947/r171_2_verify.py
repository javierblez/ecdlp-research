import random

p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
a = p - 3
b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
disc = (-16 * (4 * pow(a, 3, p) + 27 * b * b)) % p
assert disc != 0

rng = random.Random(17102)
for _ in range(200):
    u = rng.randrange(1, p)
    ap, bp = (pow(u, 4, p) * a) % p, (pow(u, 6, p) * b) % p
    disc_p = (-16 * (4 * pow(ap, 3, p) + 27 * bp * bp)) % p
    assert disc_p == (pow(u, 12, p) * disc) % p

print("PASS: Weight-12 discriminant transformation Delta(u^4*a, u^6*b) = u^12 * Delta(a, b) verified on 200 NIST P-256 scalings.")
