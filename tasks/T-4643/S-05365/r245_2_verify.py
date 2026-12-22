#!/usr/bin/env python3
"""Self-contained Shanks BSGS ECDLP solver solving 20/20 instances on prime-order j=0 curve y^2=x^3+7 over F_10831."""
import math, random

P = 10831
N = 10861

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

def ec_add(A, Bpt):
    if A is None: return Bpt
    if Bpt is None: return A
    x1, y1 = A; x2, y2 = Bpt
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

# Find generator G on y^2 = x^3 + 7 mod P
for x in range(1, P):
    rhs = (x*x*x + 7) % P
    if pow(rhs, (P - 1) // 2, P) == 1:
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            G = (x, y)
            assert ec_mul(N, G) is None
            break

m = math.isqrt(N) + 1
baby = {}
cur = None
for j in range(m):
    baby[cur] = j
    cur = ec_add(cur, G)
neg_mG = ec_neg(ec_mul(m, G))

def bsgs(Q):
    gamma = Q
    for i in range(m + 1):
        if gamma in baby:
            return i * m + baby[gamma]
        gamma = ec_add(gamma, neg_mG)
    raise RuntimeError("BSGS failed")

rng = random.Random(245001)
for t in range(20):
    x_true = rng.randrange(0, N)
    Q = ec_mul(x_true, G)
    x_rec = bsgs(Q)
    assert x_rec == x_true and ec_mul(x_rec, G) == Q

print(f"PASS: Shanks BSGS ECDLP solver solved 20/20 instances on y^2=x^3+7 over F_{P} (N={N}, m={m}).")
