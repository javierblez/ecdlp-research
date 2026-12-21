#!/usr/bin/env python3
"""Self-contained verifier for R221: real Pollard's Kangaroo (Lambda) interval ECDLP
solver solving 20/20 bounded-interval instances x in [0, 2000] on y^2 = x^3 + x + 28 over F_10007."""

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

JUMPS = [1 << j for j in range(6)]  # [1, 2, 4, 8, 16, 32], mean ~10.5
JUMP_PTS = [ec_mul(s, G) for s in JUMPS]
BOUND = 2000

# Tame kangaroo walk from b = BOUND for 600 steps, recording all traps
traps = {}
T = ec_mul(BOUND, G)
dT = 0
for _ in range(600):
    traps[T] = dT
    idx = 0 if T is None else (T[0] % len(JUMPS))
    T = ec_add(T, JUMP_PTS[idx])
    dT += JUMPS[idx]
traps[T] = dT

def kangaroo_solve(Y):
    W = Y
    dW = 0
    for _ in range(1200):
        if W in traps:
            return (BOUND + traps[W] - dW) % N
        idx = 0 if W is None else (W[0] % len(JUMPS))
        W = ec_add(W, JUMP_PTS[idx])
        dW += JUMPS[idx]
    raise RuntimeError("Kangaroo missed trap")

for i in range(1, 21):
    sk = (i * 97 + 13) % BOUND
    Y = ec_mul(sk, G)
    assert kangaroo_solve(Y) == sk

print("PASS: Real Pollard's Kangaroo solved 20/20 interval ECDLP instances x in [0, 2000] over F_10007.")
