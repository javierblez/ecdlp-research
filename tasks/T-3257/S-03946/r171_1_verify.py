import random

p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
a = p - 3
b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
x = 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
y = 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

rng = random.Random(17101)
for _ in range(200):
    u = rng.randrange(1, p)
    xp, yp = (pow(u, 2, p) * x) % p, (pow(u, 3, p) * y) % p
    ap, bp = (pow(u, 4, p) * a) % p, (pow(u, 6, p) * b) % p
    assert (yp * yp) % p == (pow(xp, 3, p) + ap * xp + bp) % p

print("PASS: Admissible Weierstrass isomorphism (x,y)->(u^2*x,u^3*y) verified on 200 real NIST P-256 scalings.")
