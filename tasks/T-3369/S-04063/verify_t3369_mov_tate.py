import random

# Real MOV Tate-pairing ECDLP attack on supersingular y^2 = x^3 + 1 over F_1019 (k=2, r=17)
p = 1019
r = 17
assert (p * p - 1) == (p - 1) * (p + 1)
assert (p + 1) % r == 0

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
    for b in bin(r)[3:]:
        l = line_eval(T, T, Q)
        T = ec_add(T, T)
        f = f2_mul(f2_mul(f, f), l)
        if T is not None:
            f = f2_mul(f, f2_inv(f2_sub(Q[0], T[0])))
        if b == '1':
            l = line_eval(T, P, Q)
            T = ec_add(T, P)
            f = f2_mul(f, l)
            if T is not None:
                f = f2_mul(f, f2_inv(f2_sub(Q[0], T[0])))
    return f2_pow(f, (p * p - 1) // r)

P0 = next(((x, 0), (y, 0)) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + 1)) % p == 0 and ec_mul((p + 1) // r, ((x, 0), (y, 0))) is not None)
P = ec_mul((p + 1) // r, P0)
inv2 = (p + 1) // 2
s3 = next(z for z in range(1, p) if (z * z) % p == 3)
zeta3 = ((p - inv2) % p, (s3 * inv2) % p)
Q_dist = (f2_mul(zeta3, P[0]), P[1])

g = miller_tate(P, Q_dist)
assert g != (1, 0) and f2_pow(g, r) == (1, 0)

# Solve 20 MOV ECDLP instances by transferring to mu_r subset F_{p^2}^*
dlog_table = {f2_pow(g, k): k for k in range(r)}
rng = random.Random(336901)
for _ in range(20):
    k_sec = rng.randrange(1, r)
    Target = ec_mul(k_sec, P)
    u = miller_tate(Target, Q_dist)
    assert dlog_table[u] == k_sec

print(f"PASS: Real MOV Tate-pairing attack solved 20/20 ECDLP instances via mu_{r} subset F_{p}^2*.")
