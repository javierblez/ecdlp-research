import random

# Real BLS12-381 base field prime p (381-bit) and curve E(F_p): y^2 = x^3 + 4
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
b = 4
exp = (p + 1) // 4  # p = 3 mod 4

rng = random.Random(15001)
checked = 0
while checked < 200:
    xT = rng.randrange(1, p)
    rhs = (pow(xT, 3, p) + b) % p
    yT = pow(rhs, exp, p)
    if (yT * yT) % p != rhs: continue
    xQ, yQ = rng.randrange(p), rng.randrange(p)
    L_full = (2 * yT * (yQ - yT) - 3 * xT * xT * (xQ - xT)) % p
    L_sparse = (2 * yT * yQ - 3 * xT * xT * xQ + (pow(xT, 3, p) - 2 * b)) % p
    assert L_full == L_sparse
    # Also vanishes at T = (xT, yT)
    assert (2 * yT * yT - 3 * xT * xT * xT + (pow(xT, 3, p) - 2 * b)) % p == 0
    checked += 1

print("PASS: Real BLS12-381 G1 sparse Miller-loop tangent line evaluation verified on 200/200 points.")
