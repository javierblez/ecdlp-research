#!/usr/bin/env python3
"""Solve 25/25 live bounded-interval ECDLP instances (width 2^12) via Pollard's Kangaroo on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def mul(k, P):
    k %= n; R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

# 16 jump steps with mean ~ 64 = sqrt(4096)
steps = [1, 2, 4, 8, 13, 19, 27, 38, 51, 67, 83, 101, 127, 151, 179, 211]
step_pts = [mul(s, G) for s in steps]

def solve_kangaroo(Q, a, b):
    # Distinguished points (x & 7 == 0) table for tame + wild
    dp = {}
    T, dT = mul(b, G), 0
    W, dW = Q, 0
    for _ in range(10000):
        idx = T[0] & 15
        T = add(T, step_pts[idx]); dT += steps[idx]
        if (T[0] & 7) == 0:
            if T in dp and dp[T][0] == "W":
                return b + dT - dp[T][1]
            dp[T] = ("T", dT)
        idx = W[0] & 15
        W = add(W, step_pts[idx]); dW += steps[idx]
        if (W[0] & 7) == 0:
            if W in dp and dp[W][0] == "T":
                return b + dp[W][1] - dW
            dp[W] = ("W", dW)
    raise RuntimeError("did not collide")

a, b = 100000, 104096
for i in range(25):
    k = a + (i * 163 + 17) % (b - a)
    Q = mul(k, G)
    k_rec = solve_kangaroo(Q, a, b)
    assert k_rec == k and mul(k_rec, G) == Q
print("PASS: 25/25 live bounded-interval secp256k1 ECDLP instances solved by Pollard's Kangaroo")
