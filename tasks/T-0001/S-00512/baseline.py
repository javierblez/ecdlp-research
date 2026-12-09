#!/usr/bin/env python3
# ECDLP classical square-root baseline: empirical confirmation on synthetic toy curves.
# Self-contained (stdlib only). Deterministic (fixed seed). No network.
# Measures expected group-operation counts of BSGS and Pollard-rho and fits the
# scaling exponent against subgroup order r, confirming the Theta(sqrt(r)) baseline.
import random, math, json

def legendre(a, p):
    a %= p
    if a == 0: return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r

class Curve:
    __slots__ = ("p", "a", "b")
    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a % p, b % p
    def is_singular(self):
        p = self.p
        return (4 * self.a ** 3 + 27 * self.b ** 2) % p == 0

INF = None
def ec_add(C, P, Q, cnt):
    cnt[0] += 1
    p = C.p
    if P is INF: return Q
    if Q is INF: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return INF
    if P == Q:
        lam = (3 * x1 * x1 + C.a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(C, k, P, cnt):
    R = INF; Q = P; k %= (C.p * 4)  # k bounded by caller
    while k > 0:
        if k & 1: R = ec_add(C, R, Q, cnt)
        Q = ec_add(C, Q, Q, cnt)
        k >>= 1
    return R

def curve_order(C):
    # #E = p + 1 + sum_x legendre(x^3+ax+b, p). O(p); only used for small p.
    p = C.p; s = 0
    for x in range(p):
        s += legendre((x * x * x + C.a * x + C.b) % p, p)
    return p + 1 + s

def point_of_order_r(C, r, cof, rng):
    for _ in range(200):
        x = rng.randrange(C.p)
        rhs = (x * x * x + C.a * x + C.b) % C.p
        if legendre(rhs, C.p) != 1 and rhs != 0:
            continue
        y = pow(rhs, (C.p + 1) // 4, C.p) if C.p % 4 == 3 else tonelli(rhs, C.p)
        if y is None or (y * y - rhs) % C.p != 0:
            continue
        Pt = (x, y)
        dummy = [0]
        G = ec_mul(C, cof, Pt, dummy)
        if G is INF: continue
        # check order r: [r]G == INF
        if ec_mul(C, r, G, dummy) is INF:
            return G
    return None

def tonelli(n, p):
    if legendre(n, p) != 1: return None
    if p % 4 == 3: return pow(n, (p + 1) // 4, p)
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while legendre(z, p) != -1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r

def bsgs(C, P, Q, r):
    cnt = [0]
    m = int(math.isqrt(r)) + 1
    table = {}
    cur = INF
    for j in range(m):
        table[cur] = j
        cur = ec_add(C, cur, P, cnt)
    # factor = [-m]P
    mP = ec_mul(C, m, P, cnt)
    negmP = INF if mP is INF else (mP[0], (-mP[1]) % C.p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % r, cnt[0]
        gamma = ec_add(C, gamma, negmP, cnt)
    return None, cnt[0]

def rho(C, P, Q, r, rng):
    # Pollard rho with 3-branch additive walk; Floyd cycle finding over subgroup order r.
    cnt = [0]
    # precompute branch steps a_i*P + b_i*Q
    br = []
    for _ in range(3):
        ai = rng.randrange(r); bi = rng.randrange(r)
        br.append((ai, bi, ec_add(C, ec_mul(C, ai, P, cnt), ec_mul(C, bi, Q, cnt), cnt)))
    def step(X, a, b):
        if X is INF: idx = 0
        else: idx = X[0] % 3
        ai, bi, S = br[idx]
        return ec_add(C, X, S, cnt), (a + ai) % r, (b + bi) % r
    a = rng.randrange(r); b = rng.randrange(r)
    X = ec_add(C, ec_mul(C, a, P, cnt), ec_mul(C, b, Q, cnt), cnt)
    A, B = a, b
    Xa, Aa, Ba = X, A, B
    for _ in range(20 * int(math.isqrt(r)) + 50):
        X, A, B = step(X, A, B)
        Xa, Aa, Ba = step(*step(Xa, Aa, Ba))
        if X == Xa:
            db = (B - Ba) % r
            if db == 0: return None, cnt[0]
            n = (Aa - A) * pow(db, -1, r) % r
            return n, cnt[0]
    return None, cnt[0]

def gen_instance(bits, rng):
    # Find prime p ~ 2^bits (p % 4 == 3), nonsingular curve of PRIME order N=r (cofactor 1),
    # so r grows monotonically with the bit size. r = #E(F_p).
    lo = 1 << bits
    for _ in range(20000):
        p = lo + rng.randrange(lo)
        if p % 4 != 3: continue
        if not is_probable_prime(p): continue
        a = rng.randrange(p); b = rng.randrange(p)
        C = Curve(p, a, b)
        if C.is_singular(): continue
        N = curve_order(C)
        if not is_probable_prime(N): continue   # prime-order curve: r = N, cofactor 1
        r = N
        G = point_of_order_r(C, r, 1, rng)
        if G is None: continue
        return C, G, r, N
    return None

def is_probable_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x * x % n
            if x == n-1: break
        else: return False
    return True

def largest_prime_factor(n):
    f = 1; d = 2
    while d * d <= n:
        while n % d == 0:
            f = max(f, d); n //= d
        d += 1
    return max(f, n)

def main():
    rng = random.Random(20261209)
    rows = []
    for bits in (12, 14, 16, 18, 20):
        inst = gen_instance(bits, rng)
        if inst is None: continue
        C, P, r, N = inst
        n = rng.randrange(1, r)
        cnt0 = [0]
        Q = ec_mul(C, n, P, cnt0)
        n_bsgs, ops_bsgs = bsgs(C, P, Q, r)
        n_rho, ops_rho = rho(C, P, Q, r, rng)
        ok_bsgs = (n_bsgs is not None) and (ec_mul_eq(C, n_bsgs, P, Q))
        ok_rho = (n_rho is not None) and (ec_mul_eq(C, n_rho, P, Q))
        rows.append({
            "bits": bits, "p": C.p, "r": r, "sqrt_r": round(math.sqrt(r), 2),
            "bsgs_ops": ops_bsgs, "bsgs_ok": ok_bsgs,
            "rho_ops": ops_rho, "rho_ok": ok_rho,
            "rho_ops_over_sqrt_r": round(ops_rho / math.sqrt(r), 3),
        })
    # fit exponent of rho_ops vs r via least squares on log-log
    import statistics
    xs = [math.log(row["r"]) for row in rows]
    ys = [math.log(row["rho_ops"]) for row in rows]
    mx = statistics.mean(xs); my = statistics.mean(ys)
    num = sum((x-mx)*(y-my) for x,y in zip(xs,ys))
    den = sum((x-mx)**2 for x in xs)
    slope = num/den if den else 0.0
    all_ok = all(row["bsgs_ok"] and row["rho_ok"] for row in rows) and len(rows) >= 4
    out = {
        "ok": bool(all_ok),
        "instances": len(rows),
        "rho_loglog_slope": round(slope, 4),
        "baseline_exponent_expected": 0.5,
        "mean_rho_ops_over_sqrt_r": round(statistics.mean(r["rho_ops_over_sqrt_r"] for r in rows), 3),
        "rows": rows,
    }
    print(json.dumps(out, separators=(",", ":")))

def ec_mul_eq(C, k, P, Q):
    return ec_mul(C, k, P, [0]) == Q

if __name__ == "__main__":
    main()
