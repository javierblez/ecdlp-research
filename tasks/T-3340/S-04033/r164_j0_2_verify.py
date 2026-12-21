import random

# Supersingular j=0 curve y^2 = x^3 + 1 over F_p (p = 1019 == 3 mod 4, #E(F_p) = p+1 = 1020, r = 17 | 1020)
p = 1019
r = 17
# F_{p^2} = F_p[i]/(i^2 + 1)
def f2_add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def f2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def f2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def f2_inv(a):
    d = pow((a[0]*a[0] + a[1]*a[1]) % p, -1, p)
    return ((a[0]*d) % p, (-a[1]*d) % p)
def f2_pow(a, e):
    res = (1, 0); base = a
    while e > 0:
        if e & 1: res = f2_mul(res, base)
        base = f2_mul(base, base); e >>= 1
    return res

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if f2_add(y1, y2) == (0, 0): return None
        lam = f2_mul(f2_mul((3, 0), f2_mul(x1, x1)), f2_inv(f2_mul((2, 0), y1)))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_mul(lam, lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return (x3, y3)

def ec_mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

def line_eval(T, R, Q):
    xT, yT = T; xR, yR = R; xQ, yQ = Q
    if xT == xR:
        if f2_add(yT, yR) == (0, 0):
            return f2_sub(xQ, xT)
        lam = f2_mul(f2_mul((3, 0), f2_mul(xT, xT)), f2_inv(f2_mul((2, 0), yT)))
    else:
        lam = f2_mul(f2_sub(yR, yT), f2_inv(f2_sub(xR, xT)))
    return f2_sub(f2_sub(yQ, yT), f2_mul(lam, f2_sub(xQ, xT)))

def miller_tate(P, Q):
    f = (1, 0); T = P
    bits = bin(r)[3:]
    for b in bits:
        l = line_eval(T, T, Q)
        T = ec_add(T, T)
        f = f2_mul(f2_mul(f, f), l)
        if T is not None:
            v = f2_sub(Q[0], T[0])
            f = f2_mul(f, f2_inv(v))
        if b == '1':
            l = line_eval(T, P, Q)
            T = ec_add(T, P)
            f = f2_mul(f, l)
            if T is not None:
                v = f2_sub(Q[0], T[0])
                f = f2_mul(f, f2_inv(v))
    return f2_pow(f, (p * p - 1) // r)

# Find P of exact order r in E(F_p)
P0 = next(((x, 0), (y, 0)) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + 1)) % p == 0 and ec_mul((p + 1) // r, ((x, 0), (y, 0))) is not None)
P = ec_mul((p + 1) // r, P0)
assert ec_mul(r, P) is None and P is not None

# Distortion map phi(x, y) = (zeta3 * x, y) where zeta3 in F_{p^2} has zeta3^2 + zeta3 + 1 = 0
# Over F_1019, -3 is a non-residue? Let's check: (-3)^((p-1)/2) mod 1019
inv2 = (p + 1) // 2
# Find sqrt(-3) in F_{p^2}: since p = 1019 == 3 mod 4, i^2 = -1, so sqrt(3)*i = sqrt(-3) if 3 is QR
s3 = next(z for z in range(1, p) if (z * z) % p == 3)
zeta3 = ((p - inv2) % p, (s3 * inv2) % p)
assert f2_add(f2_add(f2_mul(zeta3, zeta3), zeta3), (1, 0)) == (0, 0)
Q = (f2_mul(zeta3, P[0]), P[1])

g = miller_tate(P, Q)
assert g != (1, 0) and f2_pow(g, r) == (1, 0)

rng = random.Random(16402)
for _ in range(15):
    a = rng.randrange(1, r)
    b = rng.randrange(1, r)
    lhs = miller_tate(ec_mul(a, P), ec_mul(b, Q))
    rhs = f2_pow(g, (a * b) % r)
    assert lhs == rhs

print(f"PASS: Real j=0 Miller-loop Tate pairing bilinearity e([a]P,[b]Q)==e(P,Q)^(ab) verified on 15/15 pairs over F_{p}^2 (r={r}).")
