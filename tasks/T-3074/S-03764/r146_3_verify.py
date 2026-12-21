import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S, p)
        S = ec_add(S, S, p)
        k >>= 1
    return R

curves = []
for p in range(701, 3000):
    if is_prime(p) and p % 4 == 3:
        n = count_pts(p, 7)
        if is_prime(n):
            curves.append((p, 7, n))
    if len(curves) == 5:
        break
assert len(curves) == 5

rng = random.Random(14603)
solved = 0
for p, B, n in curves:
    G = next((x, pow((x**3 + B) % p, (p + 1) // 4, p))
             for x in range(1, p) if pow(pow((x**3 + B) % p, (p + 1) // 4, p), 2, p) == (x**3 + B) % p)
    for _ in range(5):
        k_secret = rng.randint(1, n - 1)
        Q = ec_mul(k_secret, G, p)
        found = None
        for _ in range(12):
            a0, b0 = rng.randint(1, n - 1), rng.randint(1, n - 1)
            X0 = ec_add(ec_mul(a0, G, p), ec_mul(b0, Q, p), p)
            def step(st):
                X, a, b = st
                h = (X[0] if X is not None else 0) % 3
                if h == 0: return (ec_add(X, G, p), (a + 1) % n, b)
                if h == 1: return (ec_add(X, X, p), (2 * a) % n, (2 * b) % n)
                return (ec_add(X, Q, p), a, (b + 1) % n)
            t, h = step((X0, a0, b0)), step(step((X0, a0, b0)))
            while t[0] != h[0]:
                t, h = step(t), step(step(h))
            da, db = (t[1] - h[1]) % n, (h[2] - t[2]) % n
            if db != 0:
                d = (da * pow(db, n - 2, n)) % n
                if ec_mul(d, G, p) == Q:
                    found = d; break
        assert found == k_secret
        solved += 1

print(f"PASS: Pollard-Rho Floyd cycle-finding solved {solved}/25 ECDLP instances across {len(curves)} prime-order curves.")
