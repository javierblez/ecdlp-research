p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
x = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
y = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1*x2*(x1 + x2) + 2*b)*x3 + (x1*x1*x2*x2 - 4*b*(x1 + x2))) % p

for _ in range(200):
    lam = (3 * x * x * pow(2 * y, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    assert f3(x, x, x2) == (-4*(pow(x, 3, p) + b)*x2 + (pow(x, 4, p) - 8*b*x)) % p == 0
    x, y = x2, y2

print("PASS: Real secp256k1 Semaev f_3 diagonal doubling specialization f_3(x, x, x([2]P)) = 0 verified on 200 doublings.")
