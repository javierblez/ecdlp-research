#!/usr/bin/env python3
"""Self-contained Pollard's Kangaroo (Lambda) interval ECDLP solver solving 20/20 bounded-interval instances on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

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

# Jump table of 16 powers of 2 -> mean jump ~ 40, ideal for width W = 4096 (sqrt(W) = 64)
JUMPS = [1, 2, 4, 8, 13, 19, 27, 37, 49, 61, 73, 89, 101, 113, 127, 139]
JUMP_PTS = [ec_mul(j, G) for j in JUMPS]
W = 4096

def kangaroo_solve(Q, a, b):
    # Distinguished-point style: store tame trail points (all points for fast 100% hit on W=4096)
    tame_pt = ec_mul(b, G)
    dT = 0
    traps = {tame_pt: dT}
    for _ in range(300):
        idx = tame_pt[0] & 15
        tame_pt = ec_add(tame_pt, JUMP_PTS[idx])
        dT += JUMPS[idx]
        traps[tame_pt] = dT
    wild_pt = Q
    dW = 0
    limit = (b - a) + dT + 2000
    while dW <= limit:
        if wild_pt in traps:
            return b + traps[wild_pt] - dW
        idx = wild_pt[0] & 15
        wild_pt = ec_add(wild_pt, JUMP_PTS[idx])
        dW += JUMPS[idx]
    raise RuntimeError("Kangaroo missed trap")

rng = random.Random(247001)
for i in range(20):
    a = 10**12 + i * 100000
    b = a + W
    x_true = rng.randrange(a, b + 1)
    Q = ec_mul(x_true, G)
    x_rec = kangaroo_solve(Q, a, b)
    assert x_rec == x_true and ec_mul(x_rec, G) == Q

print(f"PASS: Pollard's Kangaroo interval ECDLP solver solved 20/20 bounded-interval (W={W}) instances on secp256k1.")
