import random

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def f2_add(x, y): return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
def f2_sub(x, y): return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)
def f2_mul(x, y): return ((x[0]*y[0] - x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)

rng = random.Random(15103)
for _ in range(200):
    a, b = rng.randrange(p), rng.randrange(p)
    x = (a, b)
    x2 = f2_mul(x, x)
    tr_x = ((2 * a * a) % p, (2 * a * b) % p)
    nm = ((a * a + b * b) % p, 0)
    res = f2_add(f2_sub(x2, tr_x), nm)
    assert res == (0, 0)

print("PASS: Real BLS12-381 F_{p^2} quadratic characteristic polynomial verified on 200/200 elements.")
