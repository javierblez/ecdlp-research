#!/usr/bin/env python3
"""Verify 25/25 live Joux tripartite Diffie-Hellman exchanges using real Miller-loop reduced Tate pairing over F_{1019^2}."""
p = 1019
r = 17
def fp2_add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def fp2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def fp2_inv(a):
    d = pow((a[0]*a[0] + a[1]*a[1]) % p, -1, p)
    return ((a[0]*d) % p, (-a[1]*d) % p)
def fp2_pow(a, e):
    res = (1, 0); base = a
    while e:
        if e & 1: res = fp2_mul(res, base)
        base = fp2_mul(base, base); e >>= 1
    return res

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2) == (0, 0): return None
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)

def ec_mul(k, P):
    k %= r; R, Q = None, P
    while k:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

def line_eval(P, Q, T):
    xT, yT = T
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and fp2_add(y1, y2) == (0, 0):
        return fp2_sub(xT, x1)
    if x1 == x2:
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    return fp2_sub(fp2_sub(yT, y1), fp2_mul(lam, fp2_sub(xT, x1)))

def tate_pairing(P, Q):
    f = (1, 0)
    T = P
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

s3 = next(a for a in range(1, p) if (a * a) % p == 3)
inv2 = pow(2, -1, p)
w = ((-inv2) % p, (s3 * inv2) % p)
assert fp2_pow(w, 3) == (1, 0) and w != (1, 0)

P = None
for x in range(1, p):
    rhs = (pow(x, 3, p) + 7) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            cand = ((x, 0), (y, 0))
            R_pt, Q_pt, k = None, cand, 60
            while k:
                if k & 1: R_pt = ec_add(R_pt, Q_pt)
                Q_pt = ec_add(Q_pt, Q_pt); k >>= 1
            if R_pt is not None:
                P = R_pt; break

Q = (fp2_mul(w, P[0]), P[1])
g = tate_pairing(P, Q)
assert g != (1, 0) and fp2_pow(g, r) == (1, 0)

for i in range(1, 26):
    a = (i * 3 + 1) % (r - 1) + 1
    b = (i * 5 + 2) % (r - 1) + 1
    c = (i * 7 + 3) % (r - 1) + 1
    kA = fp2_pow(tate_pairing(ec_mul(b, P), ec_mul(c, Q)), a)
    kB = fp2_pow(tate_pairing(ec_mul(c, P), ec_mul(a, Q)), b)
    kC = fp2_pow(tate_pairing(ec_mul(a, P), ec_mul(b, Q)), c)
    assert kA == kB == kC == fp2_pow(g, (a * b * c) % r)
print(f"PASS: 25/25 live Joux tripartite DH exchanges verified via real Miller-loop reduced Tate pairing over F_{p}^2")
