curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 0, 7,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    ("P-256", 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
     0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc,
     0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
     0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
     0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5),
]
for name, p, a, b, Gx, Gy in curves:
    x, y = Gx, Gy
    for _ in range(100):
        lhs = (pow(3*x*x + a, 2, p) - 8*x*(pow(x, 3, p) + a*x + b)) % p
        rhs = (pow(x, 4, p) - 2*a*x*x - 8*b*x + a*a) % p
        assert lhs == rhs
        lam = ((3*x*x + a) * pow(2*y, -1, p)) % p
        x2 = (lam*lam - 2*x) % p
        y2 = (lam*(x - x2) - y) % p
        assert x2 == (rhs * pow(4*y*y, -1, p)) % p
        x, y = x2, y2

print("PASS: Doubling x([2]P) numerator identity verified on 200 doublings across real secp256k1 & NIST P-256.")
