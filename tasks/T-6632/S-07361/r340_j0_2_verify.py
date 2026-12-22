import random

# Verify Miller tangent-line doubling cubic factorization (x-x0)^2*(x-x3) == x^3 + b - (m*x + c)^2 on 25 live BLS12-381 G1 tangents
u = -0xd201000000010000
r = u**4 - u**2 + 1
p = ((u - 1)**2 * r) // 3 + u
b = 4
Bx = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
By = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

def ec_add(P, Q):
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        m = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

P = (Bx, By)
rng = random.Random(3402)
for _ in range(25):
    x0, y0 = P
    m = (3 * x0 * x0 * pow(2 * y0, p - 2, p)) % p
    c = (y0 - m * x0) % p
    x3 = (m * m - 2 * x0) % p
    for _ in range(3):
        x = rng.randrange(p)
        lhs = (pow(x - x0, 2, p) * (x - x3)) % p
        rhs = (pow(x, 3, p) + b - pow((m * x + c) % p, 2, p)) % p
        assert lhs == rhs
    P = ec_add(P, (Bx, By))
print("PASS: 25/25 live BLS12-381 G1 Miller tangent lines verify exact doubling cubic factorization")
