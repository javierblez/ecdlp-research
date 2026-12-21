#!/usr/bin/env python3
"""Self-contained verifier for R219: real Pohlig-Hellman ECDLP solver using
subgroup projections + CRT lifting on 20/20 composite-order instances on
y^2 = x^3 + 7 over F_10007 (group order N = 10008 = 2^3 * 3^2 * 139)."""

P = 10007
N = 10008  # p ≡ 2 mod 3 => supersingular y^2 = x^3 + 7 has #E = p + 1 = 10008 = 8 * 9 * 139

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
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

# Find a point G of exact order N = 10008
G = None
for x in range(1, P):
    rhs = (x*x*x + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if (y * y) % P == rhs:
        cand = (x, y)
        if ec_mul(N, cand) is None and ec_mul(N // 2, cand) is not None and ec_mul(N // 3, cand) is not None and ec_mul(N // 139, cand) is not None:
            G = cand
            break
assert G is not None

FACTORS = [8, 9, 139]

def dlog_small(base, target, order):
    cur = None
    for k in range(order):
        if cur == target:
            return k
        cur = ec_add(cur, base)
    raise RuntimeError("not found")

def pohlig_hellman(Y):
    rem = 0; mod = 1
    for q in FACTORS:
        cof = N // q
        rq = dlog_small(ec_mul(cof, G), ec_mul(cof, Y), q)
        # CRT merge (rem mod mod) and (rq mod q)
        u = pow(mod, -1, q)
        rem = rem + mod * ((u * (rq - rem)) % q)
        mod *= q
    return rem % N

for i in range(1, 21):
    sk = (i * 499 + 17) % N
    Y = ec_mul(sk, G)
    assert pohlig_hellman(Y) == sk

print("PASS: Real Pohlig-Hellman CRT solver solved 20/20 ECDLP instances on y^2 = x^3 + 7 over F_10007 (N=10008).")
