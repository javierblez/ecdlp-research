p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
x = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
y = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

for _ in range(200):
    lhs = (pow(3*x*x, 2, p) - 8*x*(pow(x, 3, p) + b)) % p
    rhs = (x * (pow(x, 3, p) - 8*b)) % p
    assert lhs == rhs
    lam = (3*x*x * pow(2*y, -1, p)) % p
    x2 = (lam*lam - 2*x) % p
    y2 = (lam*(x - x2) - y) % p
    assert x2 == (rhs * pow(4*y*y, -1, p)) % p
    x, y = x2, y2

print("PASS: j=0 doubling x-numerator x*(x^3 - 8*b)/(4*y^2) == x([2]P) verified on 200 real secp256k1 doublings.")
