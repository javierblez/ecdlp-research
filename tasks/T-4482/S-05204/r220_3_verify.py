#!/usr/bin/env python3
"""Self-contained verifier for R220: real Shanks BSGS ECDLP solver solving
20/20 discrete logarithm instances on y^2 = x^3 + x + 28 over F_10007 (prime order n = 9851)."""

import math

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

def ec_neg(U): return None if U is None else (U[0], (-U[1]) % P)
def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

m = math.isqrt(N) + 1
baby = {}
cur = None
for j in range(m):
    baby[cur] = j
    cur = ec_add(cur, G)
neg_mG = ec_neg(cur)

def bsgs_solve(Y):
    gamma = Y
    for i in range(m + 1):
        if gamma in baby:
            return (i * m + baby[gamma]) % N
        gamma = ec_add(gamma, neg_mG)
    raise RuntimeError("BSGS failed")

for i in range(1, 21):
    sk = (i * 479 + 23) % N
    Y = ec_mul(sk, G)
    assert bsgs_solve(Y) == sk

print("PASS: Real Shanks BSGS solved 20/20 ECDLP instances on y^2 = x^3 + x + 28 over F_10007 (n=9851).")
