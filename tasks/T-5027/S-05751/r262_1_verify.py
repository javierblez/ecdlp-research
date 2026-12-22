#!/usr/bin/env python3
"""Full Pohlig-Hellman + CRT ECDLP solver on a smooth-order elliptic curve over F_p (20/20 exact solves)."""
# Curve y^2 = x^3 + x + 1 over F_1000003; find exact order via BSGS / factor small order curve
# Use p = 10007, y^2 = x^3 + 2*x + 3: let's compute exact order inline so 100% self-contained!
def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac

# Pick a prime p = 10007 and b such that #E(F_p) is smooth and cyclic
p, a, b = 10007, 1, 6
# Exact point count over F_10007 (takes < 0.02s)
N = 1
for x in range(p):
    rhs = (x * x * x + a * x + b) % p
    if rhs == 0:
        N += 1
    elif pow(rhs, (p - 1) // 2, p) == 1:
        N += 2

# Find a smooth curve if N has a large prime factor
while max(factorize(N)) > 100:
    b += 1
    N = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0: N += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: N += 2

fac = factorize(N)
# Find a point of exact order N (or largest subgroup order)
G = None
for x in range(p):
    rhs = (x * x * x + a * x + b) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            cand = (x, y)
            if ec_mul(N, cand, a, p) is None and all(ec_mul(N // q, cand, a, p) is not None for q in fac):
                G = cand
                break
assert G is not None, "Could not find generator"

def solve_prime_power(P, Q, N, q, e):
    pe = q ** e
    m = N // pe
    P_sub = ec_mul(m, P, a, p)
    Q_sub = ec_mul(m, Q, a, p)
    P_base = ec_mul(q ** (e - 1), P_sub, a, p)
    k = 0
    for j in range(e):
        rhs = ec_mul(q ** (e - 1 - j), ec_add(Q_sub, ec_neg(ec_mul(k, P_sub, a, p), p), a, p), a, p)
        # Small discrete log in order-q subgroup
        cur = None
        digit = None
        for d in range(q):
            if cur == rhs:
                digit = d
                break
            cur = ec_add(cur, P_base, a, p)
        assert digit is not None
        k += digit * (q ** j)
    return k, pe

def crt(pairs):
    x, M = 0, 1
    for r, m in pairs:
        inv = pow(M, -1, m)
        x = x + M * (((r - x) * inv) % m)
        M *= m
    return x % M

solved = 0
for idx in range(20):
    k_true = (idx * 487 + 19) % N
    Q = ec_mul(k_true, G, a, p)
    rems = []
    for q, e in fac.items():
        r_qe, pe = solve_prime_power(G, Q, N, q, e)
        # Explicitly verify subgroup projection identity m*Q == (k mod pe)*(m*G)
        m = N // pe
        assert ec_mul(m, Q, a, p) == ec_mul(r_qe, ec_mul(m, G, a, p), a, p)
        rems.append((r_qe, pe))
    k_rec = crt(rems)
    assert k_rec == k_true, f"PH mismatch: {k_rec} != {k_true}"
    solved += 1

print(f"PASS: Pohlig-Hellman + CRT solved {solved}/20 ECDLP instances on y^2=x^3+x+{b}/F_{p} (N={N}, factors={fac})")
