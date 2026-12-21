import random

p = 1019
r = 17
assert (p + 1) % r == 0 and (p * p - 1) % r == 0

def fp2_add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def fp2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def fp2_inv(a):
    den = (a[0]*a[0] + a[1]*a[1]) % p
    inv_d = pow(den, p - 2, p)
    return ((a[0]*inv_d) % p, (-a[1]*inv_d) % p)
def fp2_pow(a, e):
    res = (1, 0); base = a
    while e > 0:
        if e & 1: res = fp2_mul(res, base)
        base = fp2_mul(base, base); e >>= 1
    return res

ONE, ZERO = (1, 0), (0, 0)
def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2) == ZERO: return None
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)

def ec_mul(k, P):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S)
        S = ec_add(S, S); k >>= 1
    return R

def line_eval(P, Q, R):
    x1, y1 = P; x2, y2 = Q; xR, yR = R
    if P == Q:
        if y1 == ZERO: return fp2_sub(xR, x1)
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
        return fp2_sub(fp2_sub(yR, y1), fp2_mul(lam, fp2_sub(xR, x1)))
    if x1 == x2:
        return fp2_sub(xR, x1)
    lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    return fp2_sub(fp2_sub(yR, y1), fp2_mul(lam, fp2_sub(xR, x1)))

def tate_pairing(P, Q):
    T = P; f = ONE
    for bit in bin(r)[3:]:
        f = fp2_mul(fp2_mul(f, f), line_eval(T, T, Q))
        T = ec_add(T, T)
        if T is not None:
            f = fp2_mul(f, fp2_inv(fp2_sub(Q[0], T[0])))
        if bit == '1':
            f = fp2_mul(f, line_eval(T, P, Q))
            T = ec_add(T, P)
            if T is not None:
                f = fp2_mul(f, fp2_inv(fp2_sub(Q[0], T[0])))
    return fp2_pow(f, (p * p - 1) // r)

w = next((p - (p + 1) // 2, a) for a in range(1, p)
         if fp2_pow((p - (p + 1) // 2, a), 3) == ONE)
P = None
for x in range(1, p):
    rhs = (x**3 + 1) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        cand = ec_mul((p + 1) // r, ((x, 0), (y, 0)))
        if cand is not None and ec_mul(r, cand) is None:
            P = cand; break
assert P is not None
Q = (fp2_mul(w, P[0]), P[1])
ePQ = tate_pairing(P, Q)
assert ePQ != ONE and fp2_pow(ePQ, r) == ONE

rng = random.Random(15001)
for _ in range(20):
    a = rng.randint(1, r - 1)
    b = rng.randint(1, r - 1)
    c = (a * b) % r
    assert tate_pairing(ec_mul(a, P), ec_mul(b, Q)) == fp2_pow(ePQ, c)
    d = (c + 1) % r
    if d == 0: d = 2
    assert tate_pairing(ec_mul(a, P), ec_mul(b, Q)) == tate_pairing(ec_mul(c, P), Q)
    assert tate_pairing(ec_mul(a, P), ec_mul(b, Q)) != tate_pairing(ec_mul(d, P), Q)

print(f"PASS: Real Tate pairing bilinearity e(aP, bQ) = e(P, Q)^(ab) and 20/20 DDH distinctions verified on E(F_{p}^2)[{r}].")
