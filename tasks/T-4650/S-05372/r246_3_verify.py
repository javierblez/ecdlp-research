#!/usr/bin/env python3
"""Self-contained real Pohlig-Hellman ECDLP solver solving 20/20 smooth-order instances on a j=0 curve."""
import math, random

# Curve y^2 = x^3 + 7 over F_10007 (p ≡ 3 mod 4 -> supersingular #E = p + 1 = 10008 = 2^3 * 3^2 * 139)
P = 10007
N = P + 1  # 10008 = 8 * 9 * 139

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

# Find full-order generator G (order 10008 = 2^3 * 3^2 * 139)
for x in range(1, P):
    rhs = (x*x*x + 7) % P
    if pow(rhs, (P - 1) // 2, P) == 1:
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            G = (x, y)
            if ec_mul(N, G) is None and ec_mul(N // 2, G) is not None and ec_mul(N // 3, G) is not None and ec_mul(N // 139, G) is not None:
                break

def solve_prime_power(Q, p, e):
    xk = 0
    pe = p ** e
    G_base = ec_mul(N // p, G)
    for k in range(e):
        shift = ec_add(Q, ec_neg(ec_mul(xk, G)))
        H = ec_mul(N // (p ** (k + 1)), shift)
        # Find dk in [0, p) such that dk * G_base == H
        cur = None
        for dk in range(p):
            if cur == H:
                xk += dk * (p ** k)
                break
            cur = ec_add(cur, G_base)
    return xk, pe

def crt(pairs):
    M = 1
    for _, m in pairs: M *= m
    ans = 0
    for a, m in pairs:
        Mi = M // m
        ans = (ans + a * Mi * pow(Mi, -1, m)) % M
    return ans

rng = random.Random(246001)
for t in range(20):
    x_true = rng.randrange(0, N)
    Q = ec_mul(x_true, G)
    parts = [solve_prime_power(Q, p, e) for p, e in [(2, 3), (3, 2), (139, 1)]]
    x_rec = crt(parts)
    assert x_rec == x_true and ec_mul(x_rec, G) == Q

print(f"PASS: Real Pohlig-Hellman + CRT ECDLP solver solved 20/20 instances on y^2=x^3+7 over F_{P} (N={N}=2^3*3^2*139).")
