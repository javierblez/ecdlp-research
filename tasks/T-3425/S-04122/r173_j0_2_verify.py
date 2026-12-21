import random

def check_bn(u):
    p = 36*u**4 + 36*u**3 + 24*u**2 + 6*u + 1
    t = 6*u**2 + 1
    v = 6*u**2 + 4*u + 1
    assert 4 * p == t * t + 3 * v * v

check_bn(4965661367192848881)  # exact BN254
rng = random.Random(17302)
for _ in range(20):
    check_bn(rng.randrange(-10**18, 10**18))

print("PASS: BN Cornacchia CM norm 4*p(u) == t(u)^2 + 3*v(u)^2 verified on exact 254-bit BN254 and 20/20 random parameters.")
