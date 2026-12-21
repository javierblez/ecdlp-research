import random

p, v = 2003, 2
def q_mul(x, y): return ((x[0]*y[0] + v*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def q_pow(x, e):
    R = (1, 0); S = x
    while e > 0:
        if e & 1: R = q_mul(R, S)
        S = q_mul(S, S); e >>= 1
    return R

rng = random.Random(14502)
for _ in range(200):
    f = (rng.randint(1, p - 1), rng.randint(1, p - 1))
    a, b = q_pow(f, p - 1)
    assert (a*a - v*b*b) % p == 1
    # Granger-Scott cyclotomic squaring: (a + bw)^2 == (2*a^2 - 1) + (2*a*b)*w
    assert q_mul((a, b), (a, b)) == ((2*a*a - 1) % p, (2*a*b) % p)

print("PASS: Granger-Scott cyclotomic squaring (a + bw)^2 = (2*a^2 - 1) + (2*a*b)*w verified on 200/200 unitary elements.")
