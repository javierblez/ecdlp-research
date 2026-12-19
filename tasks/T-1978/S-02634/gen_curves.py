#!/usr/bin/env python3
# Fresh T-1978 curve/target generator (reviewed/owned by w08-8436).
import json, math

SEED = 20261219

def splitmix(state):
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = z ^ (z >> 31)
    return state, z

class RNG:
    def __init__(self, seed):
        self.s = seed & 0xFFFFFFFFFFFFFFFF
    def next(self):
        self.s, z = splitmix(self.s)
        return z
    def below(self, n):
        return self.next() % n

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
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
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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

def padd(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def pmul(k, P, p, a):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p, a)
        Q = padd(Q, Q, p, a)
        k >>= 1
    return R

def main():
    rng = RNG(SEED)
    curves = []
    # find 10 curves
    tries = 0
    while len(curves) < 10:
        tries += 1
        # r in (2^35, 2^36), odd, not divisible by small primes handled by is_prime
        r = (1 << 35) + rng.below((1 << 36) - (1 << 35) - 3) + 2
        if r % 2 == 0: r += 1
        if not is_prime(r): continue
        p = 6 * r - 1
        if not is_prime(p): continue
        # find point R on y^2 = x^3 + 1
        pts = None
        x = rng.below(p)
        for off in range(200):
            xx = (x + off) % p
            rhs = (xx * xx % p * xx + 1) % p
            yy = sqrt_mod(rhs, p)
            if yy is not None:
                pts = (xx, yy); break
        if pts is None: continue
        P = pmul(6, pts, p, 0)
        if P is None: continue
        if pmul(r, P, p, 0) is not None: continue
        # certify independently quickly
        if P[1] * P[1] % p != (P[0] ** 3 + 1) % p: continue
        targets = [1 + rng.below(r - 1) for _ in range(64)]
        curves.append({'id': len(curves), 'p': p, 'r': r, 'a': 0, 'b': 1, 'P': [P[0], P[1]], 'targets': targets})
    # verify all again and print
    for c in curves:
        assert is_prime(c['p']) and is_prime(c['r'])
        assert pmul(c['r'], tuple(c['P']), c['p'], 0) is None
        assert c['P'][1] ** 2 % c['p'] == (c['P'][0] ** 3 + 1) % c['p']
        Qs = [pmul(k, tuple(c['P']), c['p'], 0) for k in c['targets']]
        assert all(q is not None for q in Qs)
        print('curve', c['id'], 'p', c['p'], 'r', c['r'], 'bits_r', c['r'].bit_length(), 'P', c['P'], 'Q0', Qs[0])
    print('tries', tries)
    doc = {'schema': 't1978.curves/1', 'seed': SEED, 'bits_r': 36, 'targets_per_curve': 64, 'curves': curves}
    open('curves_t1978.json', 'w', encoding='utf-8').write(json.dumps(doc, separators=(',', ':')))
    # engine TSV: cid p r Px Py n0 .. n63  (then jump seeds are engine-derived from curve/session)
    with open('curves.tsv', 'w', encoding='utf-8', newline='') as f:
        for c in curves:
            f.write('%d %d %d %d %d ' % (c['id'], c['p'], c['r'], c['P'][0], c['P'][1]))
            f.write(' '.join(str(t) for t in c['targets']) + '\n')

if __name__ == '__main__':
    main()
