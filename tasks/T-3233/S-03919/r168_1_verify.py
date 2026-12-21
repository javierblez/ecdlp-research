import random

# Real NIST P-256: y^2 = x^3 - 3*x + b mod p
p = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
a = p - 3
b = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
Gx = 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
Gy = 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
assert (Gy*Gy - (pow(Gx, 3, p) + a*Gx + b)) % p == 0

def add_aff(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

rng = random.Random(16801)
P = (Gx, Gy)
for _ in range(200):
    Z = rng.randrange(1, p)
    X, Y = (P[0] * Z) % p, (P[1] * Z) % p
    assert (Y * Y * Z) % p == (pow(X, 3, p) + a * X * Z * Z + b * pow(Z, 3, p)) % p
    P = add_aff(P, (Gx, Gy))

print("PASS: Real NIST P-256 homogeneous projective curve equation Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 verified on 200/200 points.")
