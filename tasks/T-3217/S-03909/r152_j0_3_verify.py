import random

p, v = 2003, 2
def q_mul(x, y): return ((x[0]*y[0] + v*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def q_pow(x, e):
    R = (1, 0); S = x
    while e > 0:
        if e & 1: R = q_mul(R, S)
        S = q_mul(S, S); e >>= 1
    return R

rng = random.Random(15203)
for _ in range(200):
    u = q_pow((rng.randrange(1, p), rng.randrange(1, p)), p - 1)
    assert (u[0]**2 - v * u[1]**2) % p == 1
    sq_direct = q_mul(u, u)
    sq_cyclo = ((2 * u[0]**2 - 1) % p, (2 * u[0] * u[1]) % p)
    assert sq_direct == sq_cyclo

print("PASS: Cyclotomic unitary squaring (a+b*w)^2 = (2*a^2-1)+(2*a*b)*w verified on 200/200 elements mod 2003.")
