#!/usr/bin/env python3
"""Run live Pollard's Rho (Floyd cycle finding) solving 25/25 ECDLP instances on a prime-order curve y^2 = x^3 + 7."""
def is_prime(m):
    if m < 2: return False
    for d in range(2, int(m**0.5) + 1):
        if m % d == 0: return False
    return True

# Find prime p > 2000 (p = 3 mod 4) where E: y^2 = x^3 + 7 has prime order n
p, n = None, None
for cand in range(2003, 5000, 4):
    if not is_prime(cand): continue
    cnt = 1
    for x in range(cand):
        rhs = (pow(x, 3, cand) + 7) % cand
        if rhs == 0: cnt += 1
        elif pow(rhs, (cand - 1) // 2, cand) == 1: cnt += 2
    if is_prime(cnt) and cnt != cand:
        p, n = cand, cnt
        break
assert p is not None and is_prime(n)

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
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

G = None
for x in range(1, p):
    rhs = (pow(x, 3, p) + 7) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        G = (x, pow(rhs, (p + 1) // 4, p))
        break
assert mul(n, G) is None

def step(state, Q):
    R, a, b = state
    if R is None: return (add(R, G), (a + 1) % n, b)
    r = R[0] % 3
    if r == 0: return (add(R, G), (a + 1) % n, b)
    elif r == 1: return (add(R, Q), a, (b + 1) % n)
    else: return (add(R, R), (2 * a) % n, (2 * b) % n)

for i in range(1, 26):
    d_true = (i * 37 + 11) % (n - 1) + 1
    Q = mul(d_true, G)
    solved = False
    for seed in range(1, 20):
        s0 = (mul(seed, G), seed % n, 0)
        t = step(s0, Q)
        h = step(step(s0, Q), Q)
        for _ in range(500):
            if t[0] == h[0]:
                db = (h[2] - t[2]) % n
                if db != 0:
                    d_rec = ((t[1] - h[1]) * pow(db, -1, n)) % n
                    assert d_rec == d_true and mul(d_rec, G) == Q
                    solved = True
                break
            t = step(t, Q)
            h = step(step(h, Q), Q)
        if solved: break
    assert solved
print(f"PASS: Live Pollard's Rho solved 25/25 ECDLP instances on y^2 = x^3 + 7 / F_{p} (prime order n={n})")
