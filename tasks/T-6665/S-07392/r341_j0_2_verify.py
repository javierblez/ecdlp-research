import random

# Verify quadratic-extension conjugation norm (u + v*w)*(u - v*w) = u^2 - gamma*v^2 and norm-1 inversion over F_{1019^2}
p = 1019
gamma = (-1) % p  # w^2 = -1 (QNR since 1019 = 3 mod 4)
def mul(a, b): return ((a[0]*b[0] + gamma*a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def pow2(a, e):
    res = (1, 0); b = a
    while e > 0:
        if e & 1: res = mul(res, b)
        b = mul(b, b); e >>= 1
    return res

rng = random.Random(3412)
for _ in range(50):
    u, v = rng.randrange(1, p), rng.randrange(1, p)
    prod = mul((u, v), (u, (-v) % p))
    assert prod == ((u*u - gamma*v*v) % p, 0)
    # Project into norm-1 cyclotomic subgroup via f^(p - 1): inverse equals conjugate!
    f = pow2((u, v), p - 1)
    f_conj = (f[0], (-f[1]) % p)
    assert mul(f, f_conj) == (1, 0)
print("PASS: 50/50 F_{1019^2} elements verify conjugation norm and norm-1 cyclotomic inversion f^(-1) = conj(f)")
