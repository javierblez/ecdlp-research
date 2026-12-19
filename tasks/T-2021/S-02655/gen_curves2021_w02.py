#!/usr/bin/env python3
"""T-2021 fresh curve generator (own code, stdlib): 10 certified 40-bit j=0 prime-order curves
y^2=x^3+b with p=1 mod 3, r 40-bit prime =1 mod 3, beta^3=1 mod p, lambda^2+lambda+1=0 mod r,
phi(x,y)=(beta*x,y)=[lambda]P. Outputs curves2021_w02.json + instances2021_w02.json."""
import hashlib, math, random, json, sys

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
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

def cornacchia(p):
    t = None
    for g in range(2, 100):
        w = pow(g, (p - 1) // 3, p)
        if w != 1:
            t = (2 * w + 1) % p; break
    if t is None: return None
    a0, b0 = p, t; lim = math.isqrt(p)
    while b0 > lim: a0, b0 = b0, a0 % b0
    x = b0; v = p - x * x
    if v >= 0 and v % 3 == 0:
        y = math.isqrt(v // 3)
        if 3 * y * y == v: return x, y
    return None

def root3(p, order):
    # element of multiplicative order 3 mod prime p with 3 | p-1
    for g in range(2, 200):
        w = pow(g, (p - 1) // 3, p)
        if w != 1: return w
    return None

def main():
    ncur = 10
    curves = []
    p = (1 << 40) - (1 << 26) + 1
    tries = 0
    while len(curves) < ncur:
        tries += 1
        while True:
            p += 2
            if p % 3 == 1 and is_prime(p): break
        rep = cornacchia(p)
        if rep is None: continue
        a, b = rep
        cand = sorted(set([a + 3 * b, a - 3 * b, -a + 3 * b, -a - 3 * b]))
        found = False
        for t in cand:
            if abs(t) > 2 * math.isqrt(p): continue
            r = p + 1 - t
            if not ((1 << 39) <= r < (1 << 40)): continue
            if r % 3 != 1 or not is_prime(r): continue
            beta = root3(p, 3)
            if beta is None or beta == 1: continue
            lam0 = root3(r, 3)
            if lam0 is None or lam0 == 1: continue
            for B in range(1, 120):
                done = False
                for att in range(60):
                    seed = int(hashlib.sha256(("T2021W02|%d|%d|%d|%d" % (len(curves), B, att, t)).encode()).hexdigest()[:16], 16)
                    x = random.Random(seed).randrange(p)
                    y = sqrt_mod((pow(x, 3, p) + B) % p, p)
                    if y is None: continue
                    P = (x, y)
                    if emul(r, P, p) is not None: continue
                    phiP = (beta * x % p, y)
                    lam = None
                    if emul(lam0, P, p) == phiP: lam = lam0
                    elif emul(lam0 * lam0 % r, P, p) == phiP: lam = lam0 * lam0 % r
                    if lam is None: continue
                    # also ensure negative y branch consistent: phi(-P)=-phi(P) automatic
                    curves.append(dict(idx=len(curves), bits=40, p=p, b=B, r=r, cofactor=1, P=[x, y], beta=beta, lam=lam))
                    done = True; found = True
                    break
                if done: break
            if found: break
        if len(curves) % 2 == 0 and curves and curves[-1]['idx'] == len(curves) - 1:
            pass
        if tries % 2000 == 0:
            print('progress', len(curves), 'tries', tries, file=sys.stderr)
    out = curves
    targets = []
    for ci, cv in enumerate(curves):
        rng = random.Random(202100000 + ci * 7919)
        for ti in range(30):
            n = rng.randrange(1, cv['r'])
            Q = emul(n, tuple(cv['P']), cv['p'])
            targets.append([ci, ti, n, [Q[0], Q[1]]])
    json.dump(curves, open('curves2021_w02.json', 'w'), separators=(',', ':'))
    json.dump(targets, open('targets2021_w02.json', 'w'), separators=(',', ':'))
    print('curves', len(curves), 'targets', len(targets), 'p bits', curves[0]['p'].bit_length(), 'r bits', curves[0]['r'].bit_length())
    for cv in curves[:2]: print({k: cv[k] for k in ('idx', 'p', 'b', 'r', 'beta', 'lam')})

if __name__ == '__main__':
    main()
