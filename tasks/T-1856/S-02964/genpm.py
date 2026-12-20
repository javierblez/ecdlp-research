#!/usr/bin/env python3
"""Generate j = 0 CM curves y^2 = x^3 + b over pseudo-Mersenne p = 2^k - c, p = 1 mod 3,
with large prime group order.  Everything re-derived here; no peer artifact is read."""
import json, random, sys

def is_prime(n, rounds=40):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    rr = random.Random(0xC0FFEE)
    for _ in range(rounds):
        a = rr.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, b * b % p
        t = t * c % p; r = r * b % p
    return r

def isqrt(n):
    if n < 0: return -1
    x = int(n ** 0.5)
    while x * x > n: x -= 1
    while (x + 1) * (x + 1) <= n: x += 1
    return x

def cornacchia_4p_3(p):
    """Solve 4p = t^2 + 3 v^2 for p = 1 mod 3."""
    x = sqrt_mod(p - 3, p)          # sqrt(-3) mod p
    if x is None: return None
    if x % 2 != 0: x = p - x        # make x even so the descent lands right
    a, b = 2 * p, x
    lim = isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    t = b
    rem = 4 * p - t * t
    if rem < 0 or rem % 3: return None
    v = isqrt(rem // 3)
    if 3 * v * v != rem: return None
    return t, v

def traces(p):
    """The six possible traces of a j = 0 curve over F_p."""
    sol = cornacchia_4p_3(p)
    if not sol: return []
    t, v = sol
    out = set()
    for s1 in (1, -1):
        tt = s1 * t
        out.add(tt)
        for s2 in (1, -1):
            num = tt + s2 * 3 * v
            if num % 2 == 0: out.add(num // 2)
    return sorted(x for x in out if abs(x) <= 2 * isqrt(p) + 2)

def padd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        if y1 == 0: return None
        l = (3 * x1 * x1 % p) * pow(2 * y1 % p, p - 2, p) % p
    else:
        l = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def pmul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p)
        Q = padd(Q, Q, p); k >>= 1
    return R

def rand_point(b, p, rr):
    while True:
        x = rr.randrange(1, p)
        yy = (x * x % p * x + b) % p
        y = sqrt_mod(yy, p)
        if y: return (x, y)

def cube_roots(p):
    """Primitive cube roots of unity mod p."""
    g = 2
    while pow(g, (p - 1) // 3, p) == 1: g += 1
    be = pow(g, (p - 1) // 3, p)
    return [be, be * be % p]

def find_curves(k, cmax, want, seed):
    rr = random.Random(seed)
    out = []
    for c in range(1, cmax, 2):
        if len(out) >= want: break
        p = (1 << k) - c
        if p % 3 != 1 or not is_prime(p): continue
        ts = traces(p)
        orders = sorted(set(p + 1 - t for t in ts))
        primes = [N for N in orders if N > 0 and is_prime(N)]
        if not primes: continue
        for r in primes:
            if len(out) >= want: break
            found = None
            for _ in range(60):
                b = rr.randrange(1, p)
                P = rand_point(b, p, rr)
                if pmul(r, P, p) is None:
                    # confirm r is the exact order of P (r prime, so order is 1 or r)
                    if P is not None:
                        found = (b, P); break
            if not found: continue
            b, P = found
            lam = None; beta = None
            for be in cube_roots(p):
                phi = ((be * P[0]) % p, P[1])
                for lm in cube_roots(r):
                    if pmul(lm, P, p) == phi:
                        beta, lam = be, lm; break
                if lam: break
            if lam is None: continue
            out.append({"p": p, "c": c, "k": k, "b": b, "r": r,
                        "P": [P[0], P[1]], "beta": beta, "lam": lam,
                        "trace": p + 1 - r})
    return out

if __name__ == "__main__":
    k = int(sys.argv[1]); want = int(sys.argv[2]); cmax = int(sys.argv[3])
    cs = find_curves(k, cmax, want, 1856 * 1000 + k)
    print("k=%d  curves found: %d  (c values: %s)"
          % (k, len(cs), [x["c"] for x in cs]))
    json.dump(cs, open("pm_curves%d.json" % k, "w"), separators=(",", ":"))
