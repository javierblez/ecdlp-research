import random

p, v = 2003, 2
def q_mul(x, y): return ((x[0]*y[0] + v*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def q_pow(x, e):
    R = (1, 0); S = x
    while e > 0:
        if e & 1: R = q_mul(R, S)
        S = q_mul(S, S); e >>= 1
    return R

rng = random.Random(14503)
for _ in range(200):
    u1 = q_pow((rng.randint(1, p - 1), rng.randint(1, p - 1)), p - 1)
    u2 = q_pow((rng.randint(1, p - 1), rng.randint(1, p - 1)), p - 1)
    assert (u1[0]**2 - v*u1[1]**2) % p == 1
    assert (u2[0]**2 - v*u2[1]**2) % p == 1
    prod = q_mul(u1, u2)
    assert (prod[0]**2 - v*prod[1]**2) % p == 1

print("PASS: Cyclotomic unitary subgroup multiplicative closure verified on 200/200 pairs mod 2003.")
