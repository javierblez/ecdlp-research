#!/usr/bin/env python3
"""T-10021 verifier: 20 prime-order ECDLP instances on E and its quadratic twist.

For every generated instance:
  * p is a prime with 2^15 <= p < 2^16; a, b in F_p with 4a^3 + 27b^2 != 0.
  * E: y^2 = x^3 + a x + b.  Its quadratic twist E' (d a non-square mod p) is
    y^2 = x^3 + a d^2 x + b d^3.
  * N_E = #E(F_p) is computed exactly by an O(p) Legendre-symbol point count.
  * r = largest prime factor of N_E (required r >= 2^13) and a point P with
    [r]P = O and P != O is constructed as P = [N_E/r] T for a generic point T,
    so order(P) = r.  n is drawn from Z/r and Q = [n]P.
  * The DLP n is recovered on E by an op-counted baby-step giant-step solve.
  * On the twist, N_E' = #E'(F_p), r' = largest prime factor (r' >= 2^13),
    r' and r are constrained so that max(r,r') <= 2 min(r,r'), a point P'
    of order r' is constructed similarly, n' is drawn from Z/r' (n' != 0) and
    Q' = [n']P'; the twist DLP n' is recovered by a fresh BSGS solve.
  * Crossover test: using only E-side data, the candidate log family
    C = { n, -n, n+t, n-t, p+1-n, p+1+n } with t = trace(E) = p+1-N_E is
    reduced mod r'.  A hit means [c]P' = Q' for some c in C, i.e. the twist
    DLP can be read off from E-side data without solving on the twist.
  * Work ratio: total BSGS point additions on the twist divided by those on E.

The final stdout line is one flat JSON object:
{"ok":true,"n_instances":20,"crossover_solves":0,"success_probability":0.0,
 "work_ratio":...,"work_ratio_min":...,"work_ratio_max":...,"runtime_s":...}
"""
import json
import math
import random
import time

SEED = 10021
N_INSTANCES = 20
MIN_R = 1 << 13
RATIO_MAX = 2

# ------------------------------------------------------------------ primality
def is_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % sp == 0:
            return n == sp
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        ok = False
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                ok = True
                break
        if not ok:
            return False
    return True


def factorize(n):
    fs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs[d] = fs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs[n] = fs.get(n, 0) + 1
    return fs


def largest_prime_factor(n):
    return max(factorize(n))


# ------------------------------------------------------------------ counting
try:
    import numpy as np
except Exception:  # numpy is available in the reproduction sandbox
    np = None


def count_points(a, b, p):
    """Exact #E(F_p) including the point at infinity, via O(p) Legendre sums."""
    if np is not None:
        x = np.arange(p, dtype=np.int64)
        rhs = (x * x * x + a * x + b) % p
        e = (p - 1) // 2
        v = rhs.copy()
        w = np.ones(p, dtype=np.int64)
        base = v.copy()
        ee = e
        while ee > 0:
            if ee & 1:
                w = (w * base) % p
            base = (base * base) % p
            ee >>= 1
        return 1 + int(np.sum(np.where(rhs == 0, 1, np.where(w == 1, 2, 0))))
    e = (p - 1) // 2
    N = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            N += 1
        elif pow(rhs, e, p) == 1:
            N += 2
    return N


# ------------------------------------------------------------------ sqrt mod p
def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("not a square")
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


# ------------------------------------------------------------------ curve ops
OPS = 0


def ec_add(P, Q, a, p):
    global OPS
    OPS += 1
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def scalar_mult(P, n, a, p):
    if n == 0 or P is None:
        return None
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def find_point(a, b, p):
    """Any affine point of y^2 = x^3 + a x + b (curve is non-singular here)."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            return (x, sqrt_mod(rhs, p))
    raise RuntimeError("no point found")


def bsgs(P, Q, r, a, p):
    """Discrete log n in [0,r) with [n]P = Q, for P of prime order r.

    Counts point additions in OPS.  Verifies the recovered n at the end.
    """
    if Q is None:
        return 0
    m = math.isqrt(r - 1) + 1
    table = {}
    acc = None
    for j in range(m):
        if acc not in table:
            table[acc] = j
        acc = ec_add(acc, P, a, p)
    mP = acc
    gamma = Q
    i = 0
    while i * m <= r:
        if gamma in table:
            j = table[gamma]
            n = (i * m + j) % r
            if scalar_mult(P, n, a, p) == Q:
                return n
        gamma = ec_add(gamma, ec_neg(mP, p), a, p)
        i += 1
    raise RuntimeError("bsgs failed")


# ------------------------------------------------------------------ instances
def random_prime(rng, lo, hi):
    while True:
        p = rng.randrange(lo, hi)
        if is_prime(p):
            return p


def nonsquare_d(p):
    for k in range(2, p):
        if pow(k, (p - 1) // 2, p) == p - 1:
            return k
    raise RuntimeError


def gen_instance(rng):
    """Generate one instance; returns None if the filters reject it."""
    for _ in range(500):
        p = random_prime(rng, 1 << 15, 1 << 16)
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        NE = count_points(a, b, p)
        if NE < 5:
            continue
        r = largest_prime_factor(NE)
        if r < MIN_R:
            continue
        T = find_point(a, b, p)
        P = scalar_mult(T, NE // r, a, p)
        if P is None:
            continue
        if scalar_mult(P, r, a, p) is not None:
            continue
        # twist
        d = nonsquare_d(p)
        a2 = a * d * d % p
        b2 = b * d * d * d % p
        N2 = count_points(a2, b2, p)
        if N2 < 5:
            continue
        r2 = largest_prime_factor(N2)
        if r2 < MIN_R:
            continue
        if max(r, r2) > RATIO_MAX * min(r, r2):
            continue
        T2 = find_point(a2, b2, p)
        P2 = scalar_mult(T2, N2 // r2, a2, p)
        if P2 is None:
            continue
        if scalar_mult(P2, r2, a2, p) is not None:
            continue
        n = rng.randrange(0, r)
        n2 = rng.randrange(1, r2)
        Q = scalar_mult(P, n, a, p)
        Q2 = scalar_mult(P2, n2, a2, p)
        if Q is None or Q2 is None:
            continue
        t = p + 1 - NE
        cands = [n, -n, n + t, n - t, p + 1 - n, p + 1 + n]
        cset = set(c % r2 for c in cands)
        crossover = 1 if n2 in cset else 0
        return dict(p=p, a=a, b=b, d=d, NE=NE, N2=N2, r=r, r2=r2,
                    n=n, n2=n2, crossover=crossover)
    raise RuntimeError("no instance")


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    insts = []
    while len(insts) < N_INSTANCES:
        insts.append(gen_instance(rng))
    total_ops1 = 0
    total_ops2 = 0
    crossover_total = 0
    ratios = []
    for inst in insts:
        p = inst["p"]
        a = inst["a"]
        d = inst["d"]
        a2 = a * d * d % p
        b2 = inst["b"] * d * d * d % p
        r = inst["r"]
        r2 = inst["r2"]
        NE = inst["NE"]
        N2 = inst["N2"]
        n = inst["n"]
        n2 = inst["n2"]
        T = find_point(a, inst["b"], p)
        P = scalar_mult(T, NE // r, a, p)
        T2 = find_point(a2, b2, p)
        P2 = scalar_mult(T2, N2 // r2, a2, p)
        Q = scalar_mult(P, n, a, p)
        Q2 = scalar_mult(P2, n2, a2, p)
        # sanity: P has order r, P2 has order r2, Q = [n]P, Q2 = [n2]P2
        assert scalar_mult(P, r, a, p) is None
        assert scalar_mult(P2, r2, a2, p) is None
        assert scalar_mult(P, n, a, p) == Q
        assert scalar_mult(P2, n2, a2, p) == Q2
        # BSGS solve on E (op-counted)
        before = OPS
        n1 = bsgs(P, Q, r, a, p)
        ops1 = OPS - before
        assert n1 == n
        # BSGS solve on twist (op-counted)
        before = OPS
        n2f = bsgs(P2, Q2, r2, a2, p)
        ops2 = OPS - before
        assert n2f == n2
        total_ops1 += ops1
        total_ops2 += ops2
        ratios.append(ops2 / ops1 if ops1 else 0.0)
        crossover_total += inst["crossover"]
    n = len(insts)
    work_ratio = (total_ops2 / total_ops1) if total_ops1 > 0 else 0.0
    res = {
        "ok": True,
        "n_instances": n,
        "crossover_solves": crossover_total,
        "success_probability": (crossover_total / n) if n else 0.0,
        "work_ratio": work_ratio,
        "work_ratio_min": min(ratios) if ratios else 0.0,
        "work_ratio_max": max(ratios) if ratios else 0.0,
        "runtime_s": round(time.time() - t0, 2),
    }
    print(json.dumps(res))


if __name__ == "__main__":
    main()
