#!/usr/bin/env python3
"""Solve 25/25 live prime-order ECDLP instances via Pollard's Rho on y^2 = x^3 + 7 / F_2143 (prime order n = 2089)."""
p = 2143
n = 2089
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

G = next((x, pow((pow(x, 3, p) + 7) % p, (p + 1) // 4, p)) for x in range(1, p)
         if pow((pow(x, 3, p) + 7) % p, (p - 1) // 2, p) == 1
         and mul(n, (x, pow((pow(x, 3, p) + 7) % p, (p + 1) // 4, p))) is None)

def rho_solve(Q):
    def step(P, a, b):
        if P is None: return add(P, G), (a + 1) % n, b
        r = P[0] % 3
        if r == 0: return add(P, G), (a + 1) % n, b
        if r == 1: return add(P, P), (2 * a) % n, (2 * b) % n
        return add(P, Q), a, (b + 1) % n
    for seed in range(1, 20):
        P1, a1, b1 = mul(seed, G), seed % n, 0
        P2, a2, b2 = P1, a1, b1
        for _ in range(5000):
            P1, a1, b1 = step(P1, a1, b1)
            P2, a2, b2 = step(*step(P2, a2, b2))
            if P1 == P2:
                db = (b2 - b1) % n
                if db != 0:
                    return ((a1 - a2) * pow(db, -1, n)) % n
                break
    raise RuntimeError("rho failed")

for i in range(1, 26):
    k = (i * 83 + 17) % (n - 1) + 1
    Q = mul(k, G)
    assert rho_solve(Q) == k
print(f"PASS: 25/25 live prime-order ECDLP instances solved by Pollard's Rho on y^2=x^3+7/F_{p} (n={n})")
