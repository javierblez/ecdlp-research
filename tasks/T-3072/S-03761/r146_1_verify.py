import random

# Prime-order elliptic curve y^2 = x^3 + 7 mod p with known prime order n
# p = 4099 (4099 = 1 mod 3) -> count order of y^2 = x^3 + 7 mod p
def count_pts(p, A, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + A * x + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

# Find a prime-order curve around p ~ 2000 for fast 25/25 Pollard-Rho Floyd solves
p, A, B, n = None, 0, 7, None
for cand_p in range(1500, 3000):
    if is_prime(cand_p) and cand_p % 4 == 3:
        ord_e = count_pts(cand_p, 0, 7)
        if is_prime(ord_e):
            p, n = cand_p, ord_e
            break
assert p is not None and is_prime(n)

def ec_add(P, Q):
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

def ec_mul(k, P):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S)
        S = ec_add(S, S)
        k >>= 1
    return R

G = None
for x in range(1, p):
    rhs = (x**3 + B) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        G = (x, y); break
assert G is not None and ec_mul(n, G) is None

def rho_solve(Q, rng):
    for _ in range(10):
        a0 = rng.randint(1, n - 1)
        b0 = rng.randint(1, n - 1)
        X0 = ec_add(ec_mul(a0, G), ec_mul(b0, Q))
        def f(state):
            X, a, b = state
            h = (X[0] if X is not None else 0) % 3
            if h == 0:
                return (ec_add(X, G), (a + 1) % n, b)
            elif h == 1:
                return (ec_add(X, X), (2 * a) % n, (2 * b) % n)
            else:
                return (ec_add(X, Q), a, (b + 1) % n)
        t = f((X0, a0, b0))
        h = f(f((X0, a0, b0)))
        while t[0] != h[0]:
            t = f(t)
            h = f(f(h))
        da = (t[1] - h[1]) % n
        db = (h[2] - t[2]) % n
        if db != 0:
            d = (da * pow(db, n - 2, n)) % n
            if ec_mul(d, G) == Q:
                return d
    return None

rng = random.Random(14601)
solved = 0
for _ in range(25):
    k_secret = rng.randint(1, n - 1)
    Q = ec_mul(k_secret, G)
    d = rho_solve(Q, rng)
    assert d == k_secret
    solved += 1

print(f"PASS: Real Pollard-Rho Floyd cycle-finding solved {solved}/25 ECDLP instances on prime-order curve y^2 = x^3 + 7 mod {p} (n={n}).")
