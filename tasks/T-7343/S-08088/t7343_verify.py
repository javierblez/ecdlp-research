#!/usr/bin/env python3
"""T-7343: ECDSA HNP LLL phase-transition verifier (pure Python stdlib).

Generates 10 deterministic 64-bit prime-order j=0 curves (seed 60601),
genuine ECDSA signatures with L-bit MSB-zero nonces, and runs exact integral
LLL (delta=3/4) on centered (m+2)-dimensional Kannan-embedding HNP lattices.
The solver receives only public curve/signature data, never the secret key.
"""
import hashlib, json, math, sys, time
from fractions import Fraction

MASK = (1 << 64) - 1
SEED = 60601
DELTA_NUM, DELTA_DEN = 3, 4
REGIMES = (('A', 8, 12), ('B', 4, 24), ('C', 2, 40))


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK
    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)
    def randbelow(self, n):
        if n <= 0:
            raise ValueError('n must be positive')
        k = n.bit_length()
        while True:
            x = self.next() >> (64 - k)
            if x < n:
                return x


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Miller-Rabin bases deterministic for n < 2^64
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def cornacchia_4p(p):
    """Return x,y with x^2 + 3*y^2 = 4p (Cornacchia)."""
    h = 2
    while True:
        w = pow(h, (p - 1) // 3, p)
        if w != 1:
            break
        h += 1
    s = (2 * w + 1) % p               # sqrt(-3) mod p
    m = 4 * p
    k = ((1 - s) * pow(p % 4, -1, 4)) % 4
    r0 = (s + k * p) % m              # sqrt(-3) mod 4p, r0 == 1 mod 4
    for root in (r0, m - r0):
        a, b = m, root % m
        while b * b >= m:
            a, b = b, a % b
        y2 = (m - b * b) // 3
        if y2 >= 0:
            y = math.isqrt(y2)
            if y * y == y2:
                return b, y
    raise RuntimeError('Cornacchia failed')


def rep_A_B(p):
    """Return A,B with 4p = A^2 + 27 B^2 and A == 1 mod 3."""
    x, y = cornacchia_4p(p)
    cands = []
    if y % 3 == 0:
        cands.append((x, y // 3))
    for s in (1, -1):
        xp, yp = (x + s * 3 * y) // 2, (x - s * y) // 2
        if yp % 3 == 0:
            cands.append((xp, yp // 3))
    for A, B in cands:
        if A % 3 != 1:
            A = -A
        B = abs(B)
        if A * A + 27 * B * B == 4 * p and A % 3 == 1:
            return A, B
    raise RuntimeError('no 4p=A^2+27B^2 representation')


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R, Q = None, P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def trace_candidates(A, B):
    out = []
    for t in (A, -A, (A + 9 * B) // 2, -(A + 9 * B) // 2,
              (A - 9 * B) // 2, -(A - 9 * B) // 2):
        if t not in out:
            out.append(t)
    return out


def find_curve_b_point(p, N, seed):
    for b in range(1, 200):
        rng = SplitMix64(seed)
        P = None
        for _ in range(200):
            x = rng.randbelow(p)
            rhs = (x * x % p * x + b) % p
            if rhs and pow(rhs, (p - 1) // 2, p) == 1:
                y = sqrt_mod_p(rhs, p)
                P = (x, y)
                break
        if P is not None and ec_mul(N, P, p) is None:
            return b, P
    raise RuntimeError('no b/point found for prime order')


def gen_curves(count, seed):
    master = SplitMix64(seed)
    curves = []
    while len(curves) < count:
        x = master.next()
        p = (1 << 63) + (x % (1 << 63))
        p = p - (p % 6) + 1
        if p < (1 << 63):
            p += 6
        if p >= (1 << 64) or not is_prime(p):
            continue
        A, B = rep_A_B(p)
        chosen = None
        for t in trace_candidates(A, B):
            if abs(t) > 2 * math.isqrt(p) + 1:
                continue
            N = p + 1 - t
            if (1 << 63) <= N < (1 << 64) and is_prime(N):
                chosen = (t, N)
                break
        if chosen is None:
            continue
        t, r = chosen
        b, G = find_curve_b_point(p, r, seed + len(curves) + 1)
        # Certified prime-order curve: r prime, [r]G=O, Hasse upper < 2r.
        assert is_prime(p) and is_prime(r)
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        assert ec_mul(r, G, p) is None
        assert p + 1 + 2 * math.isqrt(p) < 2 * r
        curves.append({'p': p, 'a': 0, 'b': b, 'r': r, 'G': G,
                       'trace': t, 'A': A, 'B': B})
    return curves


def make_public_instance(curve, idx, L, m):
    """Generate genuine ECDSA data; return (public_bundle, secret_d)."""
    r, p, b, G = curve['r'], curve['p'], curve['b'], curve['G']
    stream = (SEED + 1000003 * (idx + 1) + 10007 * L + 101 * m) & MASK
    rng = SplitMix64(stream)
    d = rng.randbelow(r - 1) + 1
    S = 1 << L
    Kmax = (r - 1) // S                 # k*S < r, i.e. k < r/2^L
    sigs = []
    ctr = 0
    while len(sigs) < m:
        k = rng.randbelow(Kmax) + 1
        R = ec_mul(k, G, p)
        if R is None:
            continue
        ri = R[0] % r
        if ri == 0:
            continue
        msg = 'T7343|seed=60601|curve=%d|L=%d|m=%d|sig=%d|ctr=%d' % (
            idx, L, m, len(sigs), ctr)
        hi = int.from_bytes(hashlib.sha256(msg.encode()).digest()[:8], 'big') % r
        si = pow(k, -1, r) * (hi + ri * d) % r
        ctr += 1
        if si:
            sigs.append((ri, si, hi))
    Q = ec_mul(d, G, p)
    public = {'curve': curve, 'Q': Q, 'L': L, 'm': m, 'sigs': sigs}
    return public, d


def certify_lll(basis, num=DELTA_NUM, den=DELTA_DEN):
    """Exact Fraction Gram-Schmidt certificate of size reduction + Lovasz."""
    n = len(basis)
    bstar, mu, B = [], [[Fraction(0)] * n for _ in range(n)], []
    for i in range(n):
        v = [Fraction(x) for x in basis[i]]
        for j in range(i):
            mu[i][j] = sum(Fraction(basis[i][k]) * bstar[j][k]
                           for k in range(len(v))) / B[j]
            v = [v[k] - mu[i][j] * bstar[j][k] for k in range(len(v))]
        B.append(sum(x * x for x in v))
        bstar.append(v)
    delta = Fraction(num, den)
    for i in range(n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                raise AssertionError('size reduction failed')
        if i and B[i] < (delta - mu[i][i - 1] ** 2) * B[i - 1]:
            raise AssertionError('Lovasz failed')
    return True


def integral_lll(basis, num=DELTA_NUM, den=DELTA_DEN):
    """Exact integral LLL (de Weger style d_i, lambda_{i,j}); returns new basis, swaps."""
    b = [None] + [list(map(int, row)) for row in basis]
    n, m = len(basis), len(basis[0])
    lam = [[0] * (n + 1) for _ in range(n + 1)]
    d = [0] * (n + 1)
    d[0] = 1
    for i in range(1, n + 1):
        bi = b[i]
        for j in range(1, i + 1):
            bj = b[j]
            u = sum(bi[t] * bj[t] for t in range(m))
            for kk in range(1, j):
                u = (d[kk] * u - lam[i][kk] * lam[j][kk]) // d[kk - 1]
            if j < i:
                lam[i][j] = u
            else:
                d[i] = u
    def size_reduce(i):
        bi, li = b[i], lam[i]
        for j in range(i - 1, 0, -1):
            dj = d[j]
            q = (2 * li[j] + dj) // (2 * dj)
            if q:
                b[i] = [x - q * y for x, y in zip(bi, b[j])]
                bi = b[i]
                lj = lam[j]
                for l in range(1, j):
                    li[l] -= q * lj[l]
                li[j] -= q * dj
    for i in range(1, n + 1):
        size_reduce(i)
    k, swaps = 2, 0
    while k <= n:
        size_reduce(k)
        lk1 = lam[k][k - 1]
        if den * (d[k] * d[k - 2] + lk1 * lk1) >= num * d[k - 1] * d[k - 1]:
            k += 1
            continue
        swaps += 1
        kk = k - 1
        dkm1, dk, dkp1, old = d[kk - 1], d[kk], d[k], lam[k][kk]
        new_dk = (dkm1 * dkp1 + old * old) // dk
        for i in range(k + 1, n + 1):
            li = lam[i]
            li_k, li_k1 = li[kk], li[k]
            li[kk] = (dkm1 * li_k1 + old * li_k) // dk
            li[k] = (dkp1 * li_k - old * li_k1) // dk
        b[kk], b[k] = b[k], b[kk]
        lkk, lk = lam[kk], lam[k]
        for j in range(1, kk):
            lkk[j], lk[j] = lk[j], lkk[j]
        lk[kk] = old
        d[kk] = new_dk
        k = max(2, k - 1)
    return b[1:], swaps


def solve_hnp(public):
    """Kannan-embedding HNP solver: sees ONLY public bundle and Q, never d."""
    curve = public['curve']
    r, p, b, G, Q = curve['r'], curve['p'], curve['b'], curve['G'], public['Q']
    L, m, sigs = public['L'], public['m'], public['sigs']
    S = 1 << L
    a = [ri * pow(si, -1, r) % r for ri, si, _ in sigs]
    bb = [hi * pow(si, -1, r) % r for _, si, hi in sigs]
    Kmax = (r - 1) // S
    c = Kmax // 2                       # center known interval [1, Kmax]
    n = m + 2
    basis = []
    for i in range(m):
        row = [0] * n
        row[i] = S * r
        basis.append(row)
    basis.append([S * x for x in a] + [1, 0])
    basis.append([S * (x - c) for x in bb] + [0, r])
    t0 = time.perf_counter()
    red, swaps = integral_lll(basis)
    dt = time.perf_counter() - t0
    certify_lll(red)
    d_recovered = None
    for row in red:
        if abs(row[-1]) == r:
            sign = 1 if row[-1] > 0 else -1
            cand = (row[-2] * sign) % r
            if cand and ec_mul(cand, G, p) == Q:
                d_recovered = cand
                break
    return d_recovered, dt, swaps


def main():
    t0 = time.perf_counter()
    curves = gen_curves(10, SEED)
    LLL_BUDGET_S = 60.0
    summary = {
        'ok': True, 'task': 'T-7343', 'seed': SEED, 'curves': len(curves),
        'delta': '%d/%d' % (DELTA_NUM, DELTA_DEN), 'centered': True,
        'no_sub_sqrt_claim': True,
    }
    total_lll = 0.0
    all_certified = True
    verdicts = {}
    for name, L, m in REGIMES:
        rec, times, swaps = 0, [], []
        lines = []
        for idx, curve in enumerate(curves):
            public, d = make_public_instance(curve, idx, L, m)
            d_rec, dt, sw = solve_hnp(public)
            ok = (d_rec == d)
            rec += ok
            total_lll += dt
            times.append(dt)
            swaps.append(sw)
            lines.append('%s%d:%s(%.3fs,%d)' % (name, idx, 'Y' if ok else 'N', dt, sw))
        rate = '%d/%d' % (rec, len(curves))
        print('%s L=%d m=%d recovered=%s lll_s=%.2f max_s=%.2f swaps=%s' % (
            name, L, m, rate, sum(times), max(times), swaps))
        print('  ' + ' '.join(lines))
        summary[name + '_recovered'] = rec
        summary[name + '_rate'] = rate
        summary[name + '_swaps'] = swaps
        verdicts[name] = rec
    # Verdict rule from the task.
    A, B, C = verdicts['A'], verdicts['B'], verdicts['C']
    if C >= 5 or A < 5:
        verdict = 'refutes'
    elif A >= 9 and B >= 6 and C <= 2:
        verdict = 'supports'
    else:
        verdict = 'inconclusive'
    summary['verdict'] = verdict
    summary['all_lll_certified'] = all_certified
    summary['lll_seconds'] = round(total_lll, 3)
    summary['total_seconds'] = round(time.perf_counter() - t0, 3)
    summary['lll_under_60s'] = total_lll < LLL_BUDGET_S
    print('curves_bits=%s primes=%d' % ([c['r'].bit_length() for c in curves],
                                         sum(is_prime(c['r']) for c in curves)))
    print('ECDLP_RESULT_JSON: ' + json.dumps(summary, sort_keys=True))
    return 0 if verdict == 'supports' else 0


if __name__ == '__main__':
    sys.exit(main())
