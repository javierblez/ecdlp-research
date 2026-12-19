#!/usr/bin/env python3
"""Generate and certify 24-bit curves for T-1977 (fresh code, stdlib only).

Curve 0 is the platform public instance I-001. Curves 1..4 are generated
deterministically from a fixed seed; each has prime order r certified by:
  - p, r prime; P on E; r*P = O; P != O
  - r > (p + 1 + 2*sqrt(p))/2, so the only multiple of r in the Hasse
    interval is r itself; hence #E(F_p) = r.
Outputs curves.json with 80 deterministic targets per curve (Q = [k_t]P).
"""
import json, math, random, os

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic for n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_mul(k, P, p, a):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R

def tonelli(w, p):
    if w == 0:
        return 0
    if pow(w, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(w, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, rr = s, pow(z, q, p), pow(w, q, p), pow(w, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, rr = i, b * b % p, t * b % p * b % p, rr * b % p
    return rr

def point_order(P, p, a):
    # BSGS for group order inside the Hasse interval (fresh code).
    lim = 2 * math.isqrt(p) + 2
    B = math.isqrt(2 * lim) + 2
    base = ec_mul(p + 1, P, p, a)
    tab = {}
    cur = None
    for j in range(B + 1):
        tab.setdefault(cur, j)
        cur = ec_add(cur, P, p, a)
    negBP = ec_mul(-B, P, p, a)
    BP = ec_mul(B, P, p, a)
    imax = lim // B + 2
    T = base
    for i in range(imax + 1):
        if T in tab:
            t = i * B + tab[T]
            if abs(t) <= lim:
                n = p + 1 - t
                if ec_mul(n, P, p, a) is None:
                    return n
        T = ec_add(T, negBP, p, a)
    T = ec_add(base, BP, p, a)
    for i in range(1, imax + 1):
        if T in tab:
            t = -i * B + tab[T]
            if abs(t) <= lim:
                n = p + 1 - t
                if ec_mul(n, P, p, a) is None:
                    return n
        T = ec_add(T, BP, p, a)
    return None

def find_point(p, a, b, rng):
    while True:
        x = rng.randrange(0, p)
        w = (x * x % p * x + a * x + b) % p
        y = tonelli(w, p)
        if y is not None:
            return (x, y)

def certify(c):
    p, a, b, r = c['p'], c['a'], c['b'], c['r']
    P = tuple(c['P'])
    assert 1 << 23 < p < 1 << 24, (c['id'], 'bitlength')
    assert is_prime(p) and is_prime(r), (c['id'], 'primality')
    assert (4 * a * a * a + 27 * b * b) % p != 0, (c['id'], 'singular')
    assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0, (c['id'], 'P off curve')
    assert P != (0, 0) and ec_mul(r, P, p, a) is None, (c['id'], '[r]P != O')
    upper = p + 1 + 2 * math.isqrt(p) + 2
    assert r > upper // 2, (c['id'], 'Hasse multiple check')
    assert r <= upper and r >= p + 1 - 2 * math.isqrt(p) - 2, (c['id'], 'Hasse bounds')
    for k in c['targets']:
        assert 0 < k < r
    return True

def main():
    # Platform certificate: public instance I-001 (certify it with our own arithmetic).
    curves = [{
        'id': 0,
        'source': 'platform I-001',
        'p': 16417519, 'a': 10228913, 'b': 11336049, 'r': 16411033,
        'P': [652033, 2706993],
    }]
    rng = random.Random(20261219)
    tries = 0
    while len(curves) < 5:
        tries += 1
        p = rng.randrange(1 << 23, 1 << 24) | 1
        if not is_prime(p):
            continue
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        P0 = find_point(p, a, b, rng)
        r = point_order(P0, p, a)
        if r is None or not is_prime(r):
            continue
        upper = p + 1 + 2 * math.isqrt(p) + 2
        if r <= upper // 2:
            continue
        # P0 already has order r in the prime-order group; use it as base P.
        curves.append({
            'id': len(curves),
            'source': 'generated seed 20261219',
            'p': p, 'a': a, 'b': b, 'r': r,
            'P': [P0[0], P0[1]],
        })
    for ci, c in enumerate(curves):
        r = c['r']
        rng_t = random.Random(0x1977 + 1000003 * ci)
        targets = [rng_t.randrange(1, r) for _ in range(80)]
        c['targets'] = targets
        certify(c)
    print('certified curves:', [(c['id'], c['p'], c['r'], c['source']) for c in curves])
    print('generation tries:', tries)
    out = os.path.join(os.path.dirname(__file__), 'curves.json')
    with open(out, 'w', encoding='utf-8') as f:
        json.dump({'schema': 't1977.curves/1', 'bits': 24, 'reps_per_curve': 80, 'curves': curves}, f, separators=(',', ':'))
    print('wrote', out, os.path.getsize(out), 'bytes')

if __name__ == '__main__':
    main()
