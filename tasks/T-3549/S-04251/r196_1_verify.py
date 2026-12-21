#!/usr/bin/env python3
"""Self-contained verifier for R196.1: Pollard's rho with Floyd cycle detection
recovering 20/20 exact discrete logs on y^2 = x^3 + x + 28 mod 10007 (n = 9851)."""
import random

P, A, B, N = 10007, 1, 28, 9851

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

G = next((x, pow((x**3 + A*x + B) % P, (P + 1) // 4, P))
         for x in range(1, 50)
         if pow((x**3 + A*x + B) % P, (P - 1) // 2, P) == 1)

rng = random.Random(196)
for trial in range(20):
    secret = rng.randrange(1, N)
    Q = ec_mul(secret, G)
    # 16-branch r-adding walk
    R_ab = [(rng.randrange(N), rng.randrange(N)) for _ in range(16)]
    R_pts = [ec_add(ec_mul(a, G), ec_mul(b, Q)) for a, b in R_ab]
    def step(pt, a, b):
        idx = (pt[0] if pt else 0) & 15
        da, db = R_ab[idx]
        return ec_add(pt, R_pts[idx]), (a + da) % N, (b + db) % N
    a0, b0 = rng.randrange(N), rng.randrange(N)
    p0 = ec_add(ec_mul(a0, G), ec_mul(b0, Q))
    t_pt, ta, tb = step(p0, a0, b0)
    h_pt, ha, hb = step(*step(p0, a0, b0))
    while t_pt != h_pt:
        t_pt, ta, tb = step(t_pt, ta, tb)
        h_pt, ha, hb = step(*step(h_pt, ha, hb))
    assert (hb - tb) % N != 0
    rec = ((ta - ha) * pow(hb - tb, -1, N)) % N
    assert rec == secret

print("PASS: Pollard's rho (Floyd) recovered 20/20 exact discrete logs on prime-order n=9851.")
