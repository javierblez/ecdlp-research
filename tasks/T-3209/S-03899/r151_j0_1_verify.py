import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def f2_conj(a): return (a[0], (-a[1]) % p)
def f2_pow(a, e):
    R = (1, 0); S = a
    while e > 0:
        if e & 1: R = f2_mul(R, S)
        S = f2_mul(S, S); e >>= 1
    return R

rng = random.Random(15101)
for i in range(200):
    x = (rng.randrange(p), rng.randrange(p))
    y = (rng.randrange(p), rng.randrange(p))
    assert f2_conj(f2_mul(x, y)) == f2_mul(f2_conj(x), f2_conj(y))
    if i < 5:
        assert f2_pow(x, p) == f2_conj(x)

print("PASS: Real BLS12-381 F_{p^2} Frobenius conjugation homomorphism verified on 200/200 pairs (plus 5 full p-th powers).")
