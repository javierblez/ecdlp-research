#!/usr/bin/env python3
"""Self-contained verifier for R192.1: Pollard Kangaroo tame-wild recovery
on 20/20 interval ECDLP instances with width W = 4096 on y^2 = x^3 + x + 28 mod 10007."""
import random

P = 10007
A, B = 1, 28
N = 9851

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

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = next((x, pow((x**3 + A*x + B) % P, (P + 1) // 4, P))
         for x in range(1, 50)
         if pow((x**3 + A*x + B) % P, (P - 1) // 2, P) == 1)

W = 4096
JUMPS = [1, 2, 4, 8, 16, 32, 64, 128]
JUMP_PTS = [ec_mul(j, G) for j in JUMPS]

rng = random.Random(192)
for trial in range(20):
    a = rng.randrange(100, 3000)
    b = a + W
    secret = rng.randrange(a, b + 1)
    Q = ec_mul(secret, G)
    # Tame kangaroo starts at b*G and records trap points
    tame_pt = ec_mul(b, G)
    dT = 0
    traps = {}
    for _ in range(300):
        idx = (tame_pt[0] if tame_pt else 0) % len(JUMPS)
        tame_pt = ec_add(tame_pt, JUMP_PTS[idx])
        dT += JUMPS[idx]
        if tame_pt is not None and (tame_pt[0] & 3) == 0:
            traps[tame_pt] = dT
    traps[tame_pt] = dT
    # Wild kangaroo starts at Q
    wild_pt = Q
    dW = 0
    rec = None
    for _ in range(600):
        if wild_pt in traps:
            rec = (b + traps[wild_pt] - dW) % N
            break
        idx = (wild_pt[0] if wild_pt else 0) % len(JUMPS)
        wild_pt = ec_add(wild_pt, JUMP_PTS[idx])
        dW += JUMPS[idx]
    assert rec == secret, f"trial {trial} failed: {rec} != {secret}"

print("PASS: Pollard Kangaroo tame-wild recovered 20/20 interval discrete logs (W=4096) on n=9851.")
