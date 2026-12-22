#!/usr/bin/env python3
# T-7405: C3-orbit quotient 4-summand (f5) target-decomposition yield at B=20.
# Fresh pure-stdlib implementation; no peer code executed.
import json, math, random, time

SEED = 828704
B = 20
NTARG = 150
BITS = [16, 16, 16, 17, 17, 17, 18, 18, 18, 18]

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q: return True
        if n % q == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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
    if p % 4 == 3: return pow(a, (p + 1)//4, p)
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1)//2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1)//2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r

def eneg(P, p): return None if P is None else (P[0], (-P[1]) % p)
def eadd(P, Q, p):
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
def emul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = eadd(R, Q, p)
        Q = eadd(Q, Q, p); k >>= 1
    return R
def oncurve(P, b, p):
    if P is None: return True
    x, y = P
    return (y * y - x * x * x - b) % p == 0

def cornacchia_traces(p):
    for b in range(1, math.isqrt(4 * p // 27) + 2):
        s = 4 * p - 27 * b * b
        if s < 0: continue
        a = math.isqrt(s)
        if a * a == s and a > 0:
            if a % 3 == 2: a = -a
            if a % 3 == 1:
                return a, b, sorted({abs(a), abs((a + 9 * b)//2), abs((a - 9 * b)//2)})
    return None

def gen_curves():
    rng = random.Random(SEED); out = []
    for tb in BITS:
        while True:
            p = rng.randrange(1 << (tb - 1), 1 << tb) | 1
            if p % 3 != 1 or not is_prime(p): continue
            ct = cornacchia_traces(p)
            if ct is None: continue
            A, Bc, ms = ct
            r = None
            for m in ms:
                for t in (m, -m):
                    cand = p + 1 - t
                    if cand > 3 and cand != p and is_prime(cand) and cand % 3 == 1 and (1 << (tb - 1)) <= cand < (1 << tb):
                        r = cand; break
                if r is not None: break
            if r is None: continue
            b = None; P = None
            for bb in range(1, p):
                PP = None
                for x in range(p):
                    rhs = (x * x * x + bb) % p
                    if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
                    y = sqrt_mod(rhs, p)
                    if y == 0 or y * y % p != rhs: continue
                    PP = (x, y); break
                if PP is not None and emul(r, PP, p) is None:
                    b = bb; P = PP; break
            if b is None: continue
            assert oncurve(P, b, p) and emul(r, P, p) is None and (r - (p + 1))**2 <= 4 * p
            assert A * A + 27 * Bc * Bc == 4 * p
            out.append({'bits': tb, 'p': p, 'b': b, 'r': r, 'P': P, 'A': A, 'Bc': Bc})
            break
    return out

def find_omega(p):
    h = 2
    while True:
        w = pow(h, (p - 1)//3, p)
        if w != 1:
            assert pow(w, 3, p) == 1 and (w * w + w + 1) % p == 0
            return w
        h += 1

def bsgs_prepare(P, r, p):
    m = math.isqrt(r) + 1
    tab = {}; cur = None
    for j in range(m):
        if cur not in tab: tab[cur] = j
        cur = eadd(cur, P, p)
    step = eneg(emul(m, P, p), p)
    return m, tab, step

def bsgs_log(Q, P, r, p, prep):
    m, tab, step = prep
    g = Q
    for i in range(m + 1):
        if g in tab:
            ans = (i * m + tab[g]) % r
            if emul(ans, P, p) == Q: return ans
        g = eadd(g, step, p)
    raise ValueError('dlog failed')

def make_fx(p, b, rng):
    xs = []; used = set()
    while len(xs) < B:
        x = rng.randrange(1, p)
        if x in used: continue
        rhs = (x * x * x + b) % p
        if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
        y = sqrt_mod(rhs, p)
        if y == 0 or y * y % p != rhs: continue
        used.add(x); xs.append(x)
    return [(x, sqrt_mod((x * x * x + b) % p, p)) for x in xs]

def make_fu(p, b, omega, rng):
    xs = []; pts = []; orbits = []; used_u = set(); o2 = omega * omega % p
    while len(orbits) < B:
        x = rng.randrange(1, p)
        u = x * x % p * x % p
        if u == 0 or u in used_u: continue
        rhs = (u + b) % p
        if rhs == 0 or pow(rhs, (p - 1)//2, p) != 1: continue
        y = sqrt_mod(rhs, p)
        if y * y % p != rhs: continue
        roots = [x, omega * x % p, o2 * x % p]
        assert len(set(roots)) == 3 and 0 not in roots
        orbits.append(u); used_u.add(u)
        for z in roots:
            xs.append(z); pts.append((z, y))
    assert len(pts) == 3 * B and len(set(x for x, y in pts)) == 3 * B
    return pts

def pair_table(pts, logs, r):
    n = len(pts); tab = {}; entries = []
    for i in range(n):
        for j in range(i + 1, n):
            for si in (1, -1):
                for sj in (1, -1):
                    s = (si * logs[i] + sj * logs[j]) % r
                    rec = (i, j, si, sj)
                    entries.append((s, i, j, si, sj))
                    tab.setdefault(s, []).append(rec)
    return tab, entries

def target_count(c, R, pts, tab, entries, r, p):
    hits = {}; ver = 0; fails = 0; triv = 0
    for S, i, j, si, sj in entries:
        T = (c - S) % r
        lst = tab.get(T)
        if not lst: continue
        for k, l, sk, sl in lst:
            if j >= k: continue  # canonical i < j < k < l
            key = (i, j, k, l)
            if key in hits: continue
            Pts = []
            for idx, sg in ((i, si), (j, sj), (k, sk), (l, sl)):
                x0, y0 = pts[idx]
                Pts.append((x0, y0 if sg == 1 else (-y0) % p))
            # exact EC closure check
            S1 = eadd(Pts[0], Pts[1], p)
            S2 = eadd(Pts[2], Pts[3], p)
            Sum = eadd(S1, S2, p)
            ver += 1
            if Sum != R:
                fails += 1; continue
            bad = False
            for a in range(4):
                for b in range(a + 1, 4):
                    if Pts[a] == eneg(Pts[b], p): bad = True
            if bad:
                triv += 1; continue
            hits[key] = ((i, si), (j, sj), (k, sk), (l, sl))
    return len(hits), ver, fails, triv

def bootstrap_ci(hu, hx, seed=7405, reps=5000):
    rng = random.Random(seed); vals = []; n = len(hu)
    for _ in range(reps):
        su = sx = 0
        for _ in range(n):
            i = rng.randrange(n); su += hu[i]; sx += hx[i]
        if sx: vals.append(su / sx)
    vals.sort()
    return [vals[int(0.025 * (len(vals) - 1))], vals[int(0.975 * (len(vals) - 1))]]

def main():
    t0 = time.time()
    curves = gen_curves()
    rows = []; tot_fu = tot_fx = 0; tot_fail = tot_triv = 0
    for ci, c in enumerate(curves):
        p, b, r, P = c['p'], c['b'], c['r'], c['P']
        omega = find_omega(p)
        phiP = (omega * P[0] % p, P[1])
        assert oncurve(phiP, b, p)
        prep = bsgs_prepare(P, r, p)
        lam = bsgs_log(phiP, P, r, p, prep)
        assert (lam * lam + lam + 1) % r == 0 and emul(lam, P, p) == phiP
        rng_x = random.Random(SEED + 1009 * ci + 11)
        rng_u = random.Random(SEED + 1009 * ci + 23)
        rng_t = random.Random(SEED + 1009 * ci + 37)
        fx = make_fx(p, b, rng_x)
        fu = make_fu(p, b, omega, rng_u)
        lx = [bsgs_log(Q, P, r, p, prep) for Q in fx]
        lu = [bsgs_log(Q, P, r, p, prep) for Q in fu]
        tabx, entx = pair_table(fx, lx, r)
        tabu, entu = pair_table(fu, lu, r)
        cs = []; seen = set()
        while len(cs) < NTARG:
            cc = rng_t.randrange(1, r)
            if cc in seen: continue
            seen.add(cc); cs.append(cc)
        hx = hu = vx = vu = fx_fail = fu_fail = tx = tu = 0
        for cc in cs:
            R = emul(cc, P, p)
            cx, v1, f1, t1 = target_count(cc, R, fx, tabx, entx, r, p)
            cu, v2, f2, t2 = target_count(cc, R, fu, tabu, entu, r, p)
            hx += cx; hu += cu; vx += v1; vu += v2
            fx_fail += f1; fu_fail += f2; tx += t1; tu += t2
        tot_fu += hu; tot_fx += hx; tot_fail += fx_fail + fu_fail; tot_triv += tx + tu
        rows.append([ci, c['bits'], p, b, r, c['A'], 3 * c['Bc'], lam, hx, hu,
                     (hu / hx if hx else None), vx, vu])
    ratio = tot_fu / tot_fx if tot_fx else None
    pred = math.comb(3 * B, 4) / math.comb(B, 4)
    ci95 = bootstrap_ci([r[9] for r in rows], [r[8] for r in rows])
    rel_err = abs(ratio / pred - 1.0) if ratio is not None else None
    band = ratio is not None and 85.0 <= ratio <= 117.0
    outside = ratio is None or ratio < 70.0 or ratio > 140.0 or tot_fail > 0
    if band and rel_err is not None and rel_err <= 0.10 and tot_fail == 0:
        verdict = 'supports'
    elif outside:
        verdict = 'refutes'
    else:
        verdict = 'inconclusive'
    out = {'ok': verdict != 'inconclusive', 'task': 'T-7405', 'seed': SEED, 'curves': len(curves),
           'B': B, 'targets_total': len(curves) * NTARG,
           'hits_Fx_total': tot_fx, 'hits_Fu_total': tot_fu, 'pooled_ratio': ratio,
           'prediction_comb': pred, 'relative_error': rel_err, 'paired_bootstrap_95ci': ci95,
           'total_failed_hits': tot_fail, 'total_trivial_cancellations': tot_triv,
           'verdict': verdict, 'no_sub_sqrt_claim': True,
           'barrier_note': ('B=20 orbit columns cover 3B=60 x-coordinates: 3x factor-base shift; S_5 partial degree '
                            'grows 3^4=81x in Bezout degree, so the asymptotic exponent is unchanged and there is no '
                            'o(sqrt(r)) claim.'),
           'rows': rows}
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, separators=(',', ':'), sort_keys=True))

if __name__ == '__main__':
    main()
