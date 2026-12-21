#!/usr/bin/env python3
"""Self-contained verifier for R189.1: Shoup GGM collision kernel and birthday
bound verification on a certified prime-order curve over F_10007."""
import random

P = 10007  # 10007 ≡ 3 (mod 4)
A = 1

def is_prime(m):
    if m < 2: return False
    if m % 2 == 0: return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0: return False
        d += 2
    return True

# Find smallest B >= 1 with prime curve order over F_10007
B, N = None, None
for b in range(1, 50):
    cnt = 1  # point at infinity
    for x in range(P):
        rhs = (x * x * x + A * x + b) % P
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (P - 1) // 2, P) == 1:
            cnt += 2
    if is_prime(cnt):
        B, N = b, cnt
        break
assert B is not None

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
        cur = ec_add(cur, cur)
        k >>= 1
    return res

G = None
for x in range(1, 50):
    rhs = (x * x * x + A * x + B) % P
    y = pow(rhs, (P + 1) // 4, P)
    if (y * y) % P == rhs:
        G = (x, y)
        break
assert G is not None and ec_mul(N, G) is None

rng = random.Random(2026)
for trial in range(20):
    secret_x = rng.randrange(1, N)
    Q = ec_mul(secret_x, G)
    seen = {}
    recovered = None
    for q in range(1, 5000):
        a = rng.randrange(N)
        b = rng.randrange(N)
        pt = ec_add(ec_mul(a, G), ec_mul(b, Q))
        if pt in seen:
            a2, b2 = seen[pt]
            if b != b2:
                assert ((a - a2) + (b - b2) * secret_x) % N == 0
                recovered = ((a2 - a) * pow(b - b2, -1, N)) % N
                break
        seen[pt] = (a, b)
    assert recovered == secret_x, f"trial {trial} failed"

print(f"PASS: Shoup GGM collision kernel recovered exact discrete log in 20/20 trials on y^2=x^3+x+{B} mod {P} (prime n={N}).")
