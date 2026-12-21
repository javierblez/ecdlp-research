import random

# BLS12-381 F_{p^2} = F_p[u]/(u^2 + 1), F_{p^6} = F_{p^2}[v]/(v^3 - xi) with xi = 1 + u
p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def f2_add(x, y): return ((x[0]+y[0])%p, (x[1]+y[1])%p)
def f2_sub(x, y): return ((x[0]-y[0])%p, (x[1]-y[1])%p)
def f2_mul(x, y): return ((x[0]*y[0]-x[1]*y[1])%p, (x[0]*y[1]+x[1]*y[0])%p)
def f2_inv(x):
    n = (x[0]*x[0] + x[1]*x[1]) % p
    in_ = pow(n, -1, p)
    return ((x[0]*in_)%p, ((-x[1])*in_)%p)
xi = (1, 1)

def f6_mul(A, B):
    a0, a1, a2 = A; b0, b1, b2 = B
    c0 = f2_add(f2_mul(a0, b0), f2_mul(xi, f2_add(f2_mul(a1, b2), f2_mul(a2, b1))))
    c1 = f2_add(f2_add(f2_mul(a0, b1), f2_mul(a1, b0)), f2_mul(xi, f2_mul(a2, b2)))
    c2 = f2_add(f2_add(f2_mul(a0, b2), f2_mul(a1, b1)), f2_mul(a2, b0))
    return (c0, c1, c2)

rng = random.Random(14401)
for _ in range(200):
    a = (rng.randrange(p), rng.randrange(p))
    b = (rng.randrange(p), rng.randrange(p))
    c = (rng.randrange(p), rng.randrange(p))
    # Adjugate (t0, t1, t2) = (a^2 - xi*b*c, xi*c^2 - a*b, b^2 - a*c)
    t0 = f2_sub(f2_mul(a, a), f2_mul(xi, f2_mul(b, c)))
    t1 = f2_sub(f2_mul(xi, f2_mul(c, c)), f2_mul(a, b))
    t2 = f2_sub(f2_mul(b, b), f2_mul(a, c))
    prod = f6_mul((a, b, c), (t0, t1, t2))
    # Norm in F_{p^2}: a^3 + xi*b^3 + xi^2*c^3 - 3*xi*a*b*c
    norm = f2_sub(
        f2_add(f2_add(f2_mul(a, f2_mul(a, a)), f2_mul(xi, f2_mul(b, f2_mul(b, b)))),
               f2_mul(f2_mul(xi, xi), f2_mul(c, f2_mul(c, c)))),
        f2_mul((3, 0), f2_mul(xi, f2_mul(a, f2_mul(b, c))))
    )
    assert prod == (norm, (0, 0), (0, 0))
    # Verify exact F_{p^6} inverse using single F_{p^2} inversion!
    inorm = f2_inv(norm)
    inv_el = (f2_mul(t0, inorm), f2_mul(t1, inorm), f2_mul(t2, inorm))
    assert f6_mul((a, b, c), inv_el) == ((1, 0), (0, 0), (0, 0))

print("PASS: Exact F_{p^6} cubic norm adjugate & single-F_{p^2}-inverse verified on 200/200 BLS12-381 tower elements.")
