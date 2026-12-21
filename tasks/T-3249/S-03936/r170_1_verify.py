import random

# Verify on both secp256k1 (a=0, b=7) and NIST P-256 (a=-3)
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
        psi3 = (3*pow(x, 4, p) + 6*a*x*x + 12*b*x - a*a) % p
        num_x2 = (pow(3*x*x + a, 2, p) - 8*x*y*y) % p
        assert (num_x2 - 4*x*y*y) % p == (-psi3) % p
        # Step to [2]P
        lam = ((3*x*x + a) * pow(2*y, -1, p)) % p
        x_new = (lam*lam - 2*x) % p
        y_new = (lam*(x - x_new) - y) % p
        assert (x_new - x) % p == ((-psi3) * pow(4*y*y, -1, p)) % p
        x, y = x_new, y_new

print("PASS: Exact 3-division polynomial x([2]P) - x(P) = -psi_3(x)/(4y^2) verified on 200 doublings across secp256k1 & P-256.")
