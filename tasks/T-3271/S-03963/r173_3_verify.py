import random, math

rng = random.Random(17303)
checked = 0
while checked < 200:
    m1 = rng.randrange(100, 10000)
    m2 = rng.randrange(100, 10000)
    if math.gcd(m1, m2) != 1: continue
    u1 = pow(m1, -1, m2)
    u2 = (1 - m1 * u1) // m2
    assert m1 * u1 + m2 * u2 == 1
    r1, r2 = rng.randrange(m1), rng.randrange(m2)
    x = r1 * (m2 * u2) + r2 * (m1 * u1)
    assert x - r1 == (r2 - r1) * u1 * m1
    assert x - r2 == (r1 - r2) * u2 * m2
    assert x % m1 == r1 and x % m2 == r2
    checked += 1

print("PASS: 2-modulus Bezout CRT recombination verified on 200/200 coprime modulus pairs.")
