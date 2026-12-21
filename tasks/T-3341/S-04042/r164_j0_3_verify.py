import random

p = 1019
r = 17
cof = (p * p - 1) // r
assert cof * r == p * p - 1

def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def f2_pow(a, e):
    res = (1, 0); base = a
    while e > 0:
        if e & 1: res = f2_mul(res, base)
        base = f2_mul(base, base); e >>= 1
    return res

rng = random.Random(16403)
nontrivial = 0
for _ in range(25):
    g = (rng.randrange(1, p), rng.randrange(1, p))
    u = f2_pow(g, cof)
    assert f2_pow(u, r) == (1, 0)
    assert f2_pow(u, r) == f2_pow(g, cof * r)
    if u != (1, 0):
        nontrivial += 1

assert nontrivial >= 15
print(f"PASS: Final-exponentiation order-{r} subgroup projection verified on 25/25 F_{p}^2* elements ({nontrivial} nontrivial mu_{r} roots).")
