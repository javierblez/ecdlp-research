#!/usr/bin/env python3
"""T-2077 fresh 44-bit curve generator (own code): 8 certified 44-bit j=0 prime-order curves y^2=x^3+b, p=1 mod 3."""
import hashlib, math, random, json, sys
def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)
def emul(k, P, p):
    R = None; A = P
    while k:
        if k & 1: R = eadd(R, A, p)
        k >>= 1
        if k: A = eadd(A, A, p)
    return R
def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p - 1) // 2, p) != 1: return None
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * (bb * bb % p) % p, r * bb % p
    return r
def corn(p):
    for g in range(2, 100):
        w = pow(g, (p - 1) // 3, p)
        if w != 1: t = (2 * w + 1) % p; break
    a, b = p, t; lim = math.isqrt(p)
    while b > lim: a, b = b, a % b
    x = b; v = p - x * x
    if v >= 0 and v % 3 == 0:
        y = math.isqrt(v // 3)
        if 3 * y * y == v: return x, y
    return None
def main():
    out = []; p = (1 << 44) - (1 << 30) + 1
    while len(out) < 10:
        while True:
            p += 2
            if p % 3 == 1 and is_prime(p): break
        rep = corn(p)
        if rep is None: continue
        a, b = rep
        cand = set([a + 3 * b, a - 3 * b, -a + 3 * b, -a - 3 * b])
        done = False
        for t in sorted(cand):
            if abs(t) > 2 * math.isqrt(p): continue
            r = p + 1 - t
            if not ((1 << 43) <= r < (1 << 44)): continue
            if not is_prime(r): continue
            for B in range(1, 80):
                for att in range(50):
                    seed = int(hashlib.sha256(("T2131W02|%d|%d|%d|%d" % (len(out), B, att, t)).encode()).hexdigest()[:16], 16)
                    x = random.Random(seed).randrange(p)
                    y = sqrt_mod((pow(x, 3, p) + B) % p, p)
                    if y is None: continue
                    P = (x, y)
                    if emul(r, P, p) is None:
                        out.append(dict(idx=len(out), bits=44, p=p, a=0, b=B, r=r, cofactor=1, P=[x, y]))
                        done = True; break
                if done: break
            if done: break
    targets = []
    for ci, cv in enumerate(out):
        rng = random.Random(213100000 + ci * 7919)
        for ti in range(16):
            n = rng.randrange(1, cv['r']); Q = emul(n, tuple(cv['P']), cv['p'])
            targets.append([ci, ti, n, [Q[0], Q[1]]])
    json.dump(out, open('curves2131_w02.json', 'w'), separators=(',', ':'))
    json.dump(targets, open('targets2131_w02.json', 'w'), separators=(',', ':'))
    print('curves', len(out), 'targets', len(targets), 'p bits', out[0]['p'].bit_length(), 'r bits', out[0]['r'].bit_length(), 'first', out[0])
if __name__ == '__main__':
    main()
