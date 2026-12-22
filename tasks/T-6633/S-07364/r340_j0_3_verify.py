# Verify vertical-line divisor symmetry y^2 - (x^3 + b) = (-y)^2 - (x^3 + b) on 25 BLS12-381 G1 & 25 BN254 points
# 1. BLS12-381 G1
u = -0xd201000000010000
r1 = u**4 - u**2 + 1
p1 = ((u - 1)**2 * r1) // 3 + u
b1 = 4
Bx = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
By = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

# 2. BN254 (alt_bn128): y^2 = x^3 + 3, generator (1, 2)
p2 = 21888242871839275222246405745257275088696311157297823662689037894645226208583
b2 = 3

def ec_add(P, Q, p):
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        m = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

P = (Bx, By)
for _ in range(25):
    x, y = P
    ny = (-y) % p1
    assert (y*y - (pow(x, 3, p1) + b1)) % p1 == 0
    assert (ny*ny - (pow(x, 3, p1) + b1)) % p1 == 0
    P = ec_add(P, (Bx, By), p1)

Q = (1, 2)
for _ in range(25):
    x, y = Q
    ny = (-y) % p2
    assert (y*y - (pow(x, 3, p2) + b2)) % p2 == 0
    assert (ny*ny - (pow(x, 3, p2) + b2)) % p2 == 0
    Q = ec_add(Q, (1, 2), p2)
print("PASS: 25/25 BLS12-381 G1 + 25/25 BN254 points verify vertical-line divisor symmetry")
