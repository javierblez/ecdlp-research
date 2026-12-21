#!/usr/bin/env python3
"""Self-contained verifier for R193.1: Shanks BSGS exact ECDLP recovery on 20/20
instances on y^2 = x^3 + x + 28 mod 10007 (prime order n = 9851)."""
import math, random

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
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_neg(U): return None if U is None else (U[0], (-U[1]) % P)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = next((x, pow((x**3 + A*x + B) % P, (P + 1) // 4, P))
         for x in range(1, 50)
         if pow((x**3 + A*x + B) % P, (P - 1) // 2, P) == 1)

m = math.isqrt(N) + 1
baby = {}
cur = None
for j in range(m):
    baby[cur] = j
    cur = ec_add(cur, G)
neg_mG = ec_neg(ec_mul(m, G))

rng = random.Random(193)
for _ in range(20):
    secret = rng.randrange(1, N)
    Q = ec_mul(secret, G)
    giant = Q
    rec = None
    for i in range(m):
        if giant in baby:
            rec = i * m + baby[giant]
            break
        giant = ec_add(giant, neg_mG)
    assert rec == secret

print(f"PASS: Shanks BSGS (m={m}) recovered 20/20 exact discrete logs on prime-order n={N}.")
