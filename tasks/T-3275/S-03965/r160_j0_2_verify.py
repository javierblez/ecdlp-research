import random

p, b = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7
w = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
assert pow(w, 3, p) == 1

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1*x2*(x1 + x2) + 2*b)*x3 + (x1*x1*x2*x2 - 4*b*(x1 + x2))) % p

rng = random.Random(16002)
for _ in range(200):
    x1, x2, x3 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
    assert f3((w*x1)%p, (w*x2)%p, (w*x3)%p) == (w * f3(x1, x2, x3)) % p

print("PASS: Real secp256k1 Semaev f_3 CM equivariance f_3(w*x1,w*x2,w*x3) = w*f_3(x1,x2,x3) verified on 200/200 triples.")
