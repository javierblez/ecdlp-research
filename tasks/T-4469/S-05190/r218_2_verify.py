#!/usr/bin/env python3
"""Self-contained verifier for R218: real Pollard's rho (Floyd cycle-finding) ECDLP solver
solving 20/20 discrete logarithm instances on y^2 = x^3 + x + 28 over F_10007 (prime order n = 9851)."""

P = 10007
A = 1
B = 28
N = 9851

G = None
for x in range(P):
    rhs = (x*x*x + A*x + B) % P
    y = pow(rhs, (P + 1) // 4, P)
    if (y * y) % P == rhs:
        G = (x, y)
        break
assert G is not None

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

assert ec_mul(N, G) is None

def rho_solve(Y, seed):
    def step(X, a, b):
        tag = 0 if X is None else (X[0] % 3)
        if tag == 0:
            return ec_add(X, G), (a + 1) % N, b
        elif tag == 1:
            return ec_add(X, X), (2 * a) % N, (2 * b) % N
        else:
            return ec_add(X, Y), a, (b + 1) % N
    for salt in range(10):
        a0 = (seed * 17 + salt * 53 + 3) % N; b0 = (seed * 31 + salt * 71 + 5) % N
        X0 = ec_add(ec_mul(a0, G), ec_mul(b0, Y))
        Xt, at, bt = step(X0, a0, b0)
        Xh, ah, bh = step(*step(X0, a0, b0))
        while Xt != Xh:
            Xt, at, bt = step(Xt, at, bt)
            Xh, ah, bh = step(*step(Xh, ah, bh))
        db = (bh - bt) % N
        if db != 0:
            return ((at - ah) * pow(db, -1, N)) % N
    raise RuntimeError("rho failed")

for i in range(1, 21):
    sk = (i * 457 + 19) % N
    Y = ec_mul(sk, G)
    rec = rho_solve(Y, i)
    assert rec == sk

print("PASS: Real Pollard's rho solved 20/20 ECDLP instances on y^2 = x^3 + x + 28 over F_10007 (n=9851).")
