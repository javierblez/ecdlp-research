import random

# Verify exact Hensel-lift Newton remainder modulo p^2 on 200 random Weierstrass cubics
rng = random.Random(3172)
for _ in range(200):
    p = rng.choice([101, 103, 107, 1009, 10007])
    x, A, B, u = (rng.randint(-500, 500) for _ in range(4))
    lhs = ((x + p*u)**3 + A*(x + p*u) + B) - (x**3 + A*x + B + p*u*(3*x*x + A))
    rhs = p*p * u*u * (3*x + p*u)
    assert lhs == rhs and lhs % (p * p) == 0
print("PASS: 200/200 Weierstrass Hensel-lift Newton remainders verified exact mod p^2")
