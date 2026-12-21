import math, random

# Real prime-order curve over F_10009 (10009 == 1 mod 3, ordinary j=0): find y^2 = x^3 + b with prime order n
p = 10009
def is_prime(m):
    if m < 2: return False
    for d in range(2, math.isqrt(m) + 1):
        if m % d == 0: return False
    return True

def curve_order(a, b):
    cnt = 1
    for x in range(p):
        rhs = (x*x*x + a*x + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

# Use a=1, find first b >= 1 with prime order over F_10009
a_c = 1
b_c, n = next((b, ord_) for b in range(1, 50) for ord_ in [curve_order(a_c, b)] if is_prime(ord_))

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = ((3 * x1 * x1 + a_c) * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)

def ec_mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

P = next((x, y) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + a_c*x + b_c)) % p == 0)
assert ec_mul(n, P) is None

# End-to-end Floyd Pollard-rho ECDLP solver with 16-branch r-adding walk
def solve_rho(Q, seed):
    rng = random.Random(seed)
    R_pts = []
    for _ in range(16):
        u = rng.randrange(1, n)
        v = rng.randrange(1, n)
        R_pts.append((ec_add(ec_mul(u, P), ec_mul(v, Q)), u, v))
    def step(st):
        X, a, b = st
        idx = 0 if X is None else (X[0] & 15)
        Ri, u, v = R_pts[idx]
        return (ec_add(X, Ri), (a + u) % n, (b + v) % n)
    for attempt in range(20):
        a0 = rng.randrange(1, n); b0 = rng.randrange(1, n)
        start = (ec_add(ec_mul(a0, P), ec_mul(b0, Q)), a0, b0)
        t = step(start)
        h = step(step(start))
        while t[0] != h[0]:
            t = step(t)
            h = step(step(h))
        db = (h[2] - t[2]) % n
        if db != 0:
            da = (t[1] - h[1]) % n
            return (da * pow(db, -1, n)) % n
    raise RuntimeError("rho failed")

rng = random.Random(17902)
for i in range(20):
    k_sec = rng.randrange(1, n)
    Q = ec_mul(k_sec, P)
    k_rec = solve_rho(Q, 179020 + i)
    assert k_rec == k_sec

print(f"PASS: End-to-end Pollard-rho ECDLP solver recovered 20/20 keys on prime-order curve y^2=x^3+{b_c} mod {p} (n={n}).")
