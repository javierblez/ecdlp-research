import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def f2_norm(a): return (a[0]*a[0] + a[1]*a[1]) % p

rng = random.Random(15102)
for _ in range(200):
    x = (rng.randrange(p), rng.randrange(p))
    y = (rng.randrange(p), rng.randrange(p))
    assert f2_norm(f2_mul(x, y)) == (f2_norm(x) * f2_norm(y)) % p

print("PASS: Real BLS12-381 F_{p^2} Frobenius norm multiplicativity verified on 200/200 pairs.")
