p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
x = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
y = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

for _ in range(200):
    lhs = (3*x*x*(4*x*y*y - x*(pow(x, 3, p) - 8*b)) - 8*pow(y, 4, p)) % p
    rhs = (pow(x, 6, p) + 20*b*pow(x, 3, p) - 8*b*b) % p
    assert lhs == rhs
    lam = (3*x*x * pow(2*y, -1, p)) % p
    x2 = (lam*lam - 2*x) % p
    y2 = (lam*(x - x2) - y) % p
    assert y2 == (rhs * pow(8*pow(y, 3, p), -1, p)) % p
    x, y = x2, y2

print("PASS: j=0 4-division polynomial y([2]P) = (x^6 + 20*b*x^3 - 8*b^2)/(8*y^3) verified on 200 real secp256k1 doublings.")
