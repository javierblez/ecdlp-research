#!/usr/bin/env python3
# T-2066 fresh curve generator: 20 certified j=0 prime-order curves per k in {24,28,32}.
# Own implementation from scratch (no peer code executed).
import json, math, random, sys

SEED = 20662026

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23):
        if a >= n: continue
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
    q = p - 1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m = s; c = pow(z, q, p); t = pow(a, q, p); r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1; t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i; c = b * b % p; t = t * c % p; r = r * b % p
    return r

def padd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def pmul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p)
        Q = padd(Q, Q, p); k >>= 1
    return R

def cornacchia_3(p):
    # find integer solutions 4p = t^2 + 3 v^2 with v integer, t>0
    # equivalent: find sqrt(-3) mod p; use Cornacchia for t^2 + 3 v^2 = 4p
    # try v from 1..sqrt(4p/3) is too slow for p~2^32? sqrt ~ 75k; fine actually (60*prime candidates ~ millions)
    # faster: use sqrt(-3) mod p via Tonelli-Shanks then Euclidean algorithm
    m = 4 * p
    r0 = sqrt_mod(p - 3, p)  # sqrt(-3) mod p
    if r0 is None: return []
    sols = []
    for s in (r0, p - r0):
        a, b = m, s
        while b * b > m:
            a, b = b, a % b
        # b^2 + 3 v^2 = 4p? check
        rem = m - b * b
        if rem % 3 == 0:
            v2 = rem // 3
            v = math.isqrt(v2)
            if v * v == v2:
                sols.append((b, v))
    return sols

def find_curve(k, rng):
    c = (rng.randrange(1, 100000) | 1) % 100000 + 1
    if c % 2 == 0: c += 1
    for _ in range(100000):
        p = (1 << k) - c
        if p > 0 and is_prime(p) and p % 3 == 1:
            sols = cornacchia_3(p)
            traces = set()
            for t, v in sols:
                if t * t + 3 * v * v == 4 * p:
                    for cand in (t, (t + 3 * v) // 2 if (t + 3 * v) % 2 == 0 else None,
                                 (t - 3 * v) // 2 if (t - 3 * v) % 2 == 0 else None):
                        if cand is None: continue
                        if abs(cand) <= 2 * math.isqrt(p) + 2:
                            traces.add(cand); traces.add(-cand)
            for T in sorted(traces):
                r = p + 1 - T
                if r <= 1 or not is_prime(r): continue
                # find curve y^2=x^3+b and point of order r
                for b in range(1, 40):
                    # find point
                    for x in range(1, 60):
                        rhs = (x * x % p * x + b) % p
                        y = sqrt_mod(rhs, p)
                        if y is None: continue
                        P = (x, y)
                        if pmul(r, P, p) is None and P != (0, 0):
                            return dict(k=k, p=p, c=c, b=b, r=r, t=T, px=x, py=y)
            # next c if none
        c += 2
        if c > 200000:
            raise RuntimeError('no curve for k=%d' % k)

def main():
    rng = random.Random(SEED)
    out = {}
    for k in (24, 28, 32):
        cs = []
        seen = set()
        while len(cs) < 20:
            cur = find_curve(k, rng)
            key = (cur['p'], cur['b'])
            # accept distinct p or distinct b; prefer distinct p mostly
            if key in seen: continue
            # verify independently
            p = cur['p']; r = cur['r']; b = cur['b']
            P = (cur['px'], cur['py'])
            assert is_prime(p) and is_prime(r)
            assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
            assert pmul(r, P, p) is None
            assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2
            seen.add(key)
            cs.append(cur)
            print('k=%d curve %d p=%d c=%d b=%d r=%d t=%d' % (k, len(cs) - 1, p, cur['c'], b, r, cur['t']), flush=True)
        out[str(k)] = cs
    json.dump(out, open('curves_t2066.json', 'w', encoding='utf-8'), separators=(',', ':'))
    with open('curves_t2066.tsv', 'w', encoding='utf-8', newline='') as f:
        for ks, cs in out.items():
            for i, c in enumerate(cs):
                f.write('%d %d %d %d %d %d %d %d\n' % (c['k'], i, c['p'], c['r'], c['px'], c['py'], c['b'], c['c']))

if __name__ == '__main__':
    main()
