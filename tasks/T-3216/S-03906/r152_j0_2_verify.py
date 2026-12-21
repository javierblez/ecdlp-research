import random

# Quadratic extension F_{p^2} = F_p[w]/(w^2 - v) modeling the top F_{p^12} / F_{p^6} cyclotomic unitary split
p, v = 2003, 2
def q_mul(x, y): return ((x[0]*y[0] + v*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def q_conj(x): return (x[0], (-x[1]) % p)
def q_pow(x, e):
    R = (1, 0); S = x
    while e > 0:
        if e & 1: R = q_mul(R, S)
        S = q_mul(S, S); e >>= 1
    return R

rng = random.Random(15202)
for _ in range(200):
    g = (rng.randrange(1, p), rng.randrange(1, p))
    u = q_pow(g, p - 1)  # unitary element: norm a^2 - v*b^2 = 1
    assert (u[0]**2 - v * u[1]**2) % p == 1
    assert q_mul(u, q_conj(u)) == (1, 0)

print("PASS: Cyclotomic unitary free-conjugation inversion u * conj(u) == 1 verified on 200/200 elements mod 2003.")
