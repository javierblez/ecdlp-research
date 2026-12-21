import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
B = 7
assert pow(beta, 3, p) == 1

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1 + x2)*(x1*x2)*x3 + (x1*x2)**2 - 4*B*(x1 + x2 + x3)) % p

rng = random.Random(16702)
for _ in range(30):
    x1, x2, x3 = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)
    lhs = f3((beta * x1) % p, (beta * x2) % p, (beta * x3) % p)
    rhs = (beta * f3(x1, x2, x3)) % p
    assert lhs == rhs

print("PASS: Semaev f_3 CM beta-equivariance f_3(beta*x) == beta*f_3(x) mod p verified on 30/30 random secp256k1 triples.")
