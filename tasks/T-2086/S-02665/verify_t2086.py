#!/usr/bin/env python3
"""T-2086 / T-2087 stdlib verifier: certifies 40 curves (20 k=28, 20 k=32),
decodes 19,200 packed rows (flags u8 + adds u24), recomputes completion/censoring,
C(1,s)/T0, q=(C(J,s)-C(1,s))/((J-1)s) with 95% curve-cluster bootstrap CIs,
tests the low-u limit (CI contains 1 and excludes 0.5 at u=1/512,1/256 for every J in {8,16,32}),
monotone u-trend / q(u)=q_inf+a*u^b fit, and a small independent Python replica.
Final stdout line a JSON object under 6 KB. No peer code imported."""
import base64, json, lzma, math, os, random, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
KS = [28, 32]
US = [1.0 / 512.0, 1.0 / 256.0, 1.0 / 128.0, 1.0 / 64.0, 1.0 / 32.0, 1.0 / 16.0]
JS = [1, 8, 16, 32]
NC = 20
NS = 20
NROW = len(KS) * len(US) * len(JS) * NC * NS
BOOT = 2000
BSEED = 20261219
M64 = (1 << 64) - 1
G = 0x9E3779B97F4A7C15


def find(name):
    for d in (HERE, os.getcwd()):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return name


def mix64(z):
    z = (z + G) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def seedof(ki, ui, ji, c, s):
    k = KS[ki]
    kidx = 0 if k == 28 else 1
    j = JS[ji]
    jidx = (j & -j).bit_length() - 1
    return mix64(((kidx + 1) << 56) ^ ((ui + 1) << 48) ^ ((jidx + 1) << 40) ^ ((c + 1) << 24) ^ ((s + 1) << 8) ^ 0x2086)


class Rng:
    def __init__(self, seed):
        self.s = seed & M64
    def next(self):
        self.s = (self.s + G) & M64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
        return z ^ (z >> 31)
    def below(self, n):
        return self.next() % n


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def padd(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def pmul(k, P, p, b):
    R = None
    Q = P
    while k:
        if k & 1:
            R = padd(R, Q, p, b)
        Q = padd(Q, Q, p, b)
        k >>= 1
    return R


def pct(sv, q):
    n = len(sv)
    pos = (n - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sv[lo]
    return sv[lo] + (sv[hi] - sv[lo]) * (pos - lo)


def replica(cur, ki, ui, ji, seed_idx):
    # independent Python replica of one engine run
    k, p, b, r, px, py = cur['k'], cur['p'], cur['b'], cur['r'], cur['px'], cur['py']
    P = (px, py)
    dpbits = round(math.log2(max(US[ui] * math.sqrt(r), 2.0)))
    s = 1 << dpbits
    mask = s - 1
    T0 = math.sqrt(math.pi * r / 2.0)
    cap = int(math.floor(20.0 * T0 + 0.5))
    J = JS[ji]
    rng = Rng(seedof(ki, ui, ji, cur['idx'], seed_idx))
    n = 1 + rng.below(r - 1)
    Q = pmul(n, P, p, b)
    incs = []
    while len(incs) < 64:
        ia = rng.below(r); ib = rng.below(r)
        ip = padd(pmul(ia, P, p, b), pmul(ib, Q, p, b), p, b)
        if ip is not None:
            incs.append((ia, ib, ip))
    def rerand():
        while True:
            a = rng.below(r); bb = rng.below(r)
            pt = padd(pmul(a, P, p, b), pmul(bb, Q, p, b), p, b)
            if pt is not None:
                return a, bb, pt
    walkers = []
    for _ in range(J):
        a, bb, pt = rerand()
        walkers.append([a, bb, pt, pt[0], 0])
    tab = {}
    adds = 0
    wi = 0
    solved = False
    limit = 8 * s
    while adds < cap and not solved:
        adds += 1
        w = walkers[wi]
        wi += 1
        if wi == J:
            wi = 0
        idx = (((w[3] * G) & M64) >> 58)
        ia, ib, ipt = incs[idx]
        np = padd(w[2], ipt, p, b)
        na = (w[0] + ia) % r
        nb = (w[1] + ib) % r
        if np is None:
            a, bb, pt = rerand()
            w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
            continue
        xn = np[0]
        since = w[4] + 1
        if (xn & mask) == 0:
            since = 0
            prev = tab.get(np)
            if prev is None:
                tab[np] = (na, nb)
            else:
                da = (na - prev[0]) % r
                db = (nb - prev[1]) % r
                good = False
                if db != 0:
                    cand = ((-da) % r) * pow(db, r - 2, r) % r
                    if pmul(cand, P, p, b) == Q:
                        good = True
                if good:
                    solved = True
                    break
                a, bb, pt = rerand()
                w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
                continue
            w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
            continue
        if since > limit:
            a, bb, pt = rerand()
            w[0], w[1], w[2], w[3], w[4] = a, bb, pt, pt[0], 0
            continue
        w[0], w[1], w[2], w[3], w[4] = na, nb, np, xn, since
    fl = (1 if solved else 0) | (2 if solved else 0) | (0 if solved else 4)
    return fl, (adds if solved else cap)


def main():
    t0 = time.time()
    doc = json.load(open(find('curves_t2086.json'), encoding='utf-8'))['curves']
    curves = {}
    for ks in ('28', '32'):
        for i, c in enumerate(doc[ks]):
            c['idx'] = i; c['k'] = int(ks)
            p, r, b, P = c['p'], c['r'], c['b'], (c['px'], c['py'])
            assert is_prime(p) and is_prime(r)
            assert p == (1 << c['k']) - c['c']
            assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
            assert pmul(r, P, p, b) is None
            assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2
            curves[(c['k'], i)] = c
    assert len(curves) == 40
    raw = None
    for nm, dec in (('rows_t2086.bin.lzma.b64', lambda x: lzma.decompress(base64.b64decode(x))), ('rows.bin', lambda x: x)):
        pth = find(nm)
        if os.path.exists(pth):
            raw = dec(open(pth, 'rb').read())
            break
    assert raw is not None and len(raw) == NROW * 4, ('rows size', len(raw) if raw else None)
    flags = [0] * NROW; adds = [0] * NROW
    cmean = [[[[0.0] * NC for _ in range(len(JS))] for _ in range(len(US))] for _ in range(len(KS))]
    csolved = [[[[0] * NC for _ in range(len(JS))] for _ in range(len(US))] for _ in range(len(KS))]
    bad = 0; solved_tot = 0; cens_tot = 0
    ti = 0
    for ki, k in enumerate(KS):
        for ui in range(len(US)):
            for ji, J in enumerate(JS):
                for ci in range(NC):
                    cur = curves[(k, ci)]
                    T0 = math.sqrt(math.pi * cur['r'] / 2.0)
                    cap = int(math.floor(20.0 * T0 + 0.5))
                    tot = 0; nsv = 0
                    for si in range(NS):
                        fl = raw[ti * 4]
                        ad = raw[ti * 4 + 1] | (raw[ti * 4 + 2] << 8) | (raw[ti * 4 + 3] << 16)
                        flags[ti] = fl; adds[ti] = ad; ti += 1
                        solved = fl & 1; ver = (fl >> 1) & 1; cen = (fl >> 2) & 1
                        if solved != ver or cen != (1 - solved) or ad > cap or (solved == 0 and ad != cap) or ad <= 0 or (fl >> 3) != 0:
                            bad += 1
                        solved_tot += solved; cens_tot += cen
                        tot += ad; nsv += solved
                    cmean[ki][ui][ji][ci] = tot / NS
                    csolved[ki][ui][ji][ci] = nsv
    # cells
    qcells = {}
    for ki, k in enumerate(KS):
        for ui, u in enumerate(US):
            T0s = [math.sqrt(math.pi * curves[(k, ci)]['r'] / 2.0) for ci in range(NC)]
            ss = [1 << round(math.log2(max(u * math.sqrt(curves[(k, ci)]['r']), 2.0))) for ci in range(NC)]
            c1T0 = [cmean[ki][ui][0][ci] / T0s[ci] for ci in range(NC)]
            qv = {}
            comp = sum(csolved[ki][ui][ji][ci] for ji in range(len(JS)) for ci in range(NC)) / float(len(JS) * NC * NS)
            for ji in range(1, len(JS)):
                J = JS[ji]
                qv[J] = [(cmean[ki][ui][ji][ci] - cmean[ki][ui][0][ci]) / ((J - 1) * ss[ci]) for ci in range(NC)]
            qcells[(ki, ui)] = (qv, c1T0, comp, ss[0])
    rng = random.Random(BSEED)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    cis = {}
    for (ki, ui), (qv, c1T0, comp, s0) in qcells.items():
        for J, arr in qv.items():
            b = sorted(sum(arr[j] for j in idx) / NC for idx in boots)
            cis[(ki, ui, J, 'q')] = (pct(b, 0.025), pct(b, 0.975))
        b = sorted(sum(c1T0[j] for j in idx) / NC for idx in boots)
        cis[(ki, ui, 0, 'c1')] = (pct(b, 0.025), pct(b, 0.975))
    # limit test and monotonicity
    limit_cells = []
    for ki, k in enumerate(KS):
        for ui in (0, 1):
            for J in JS[1:]:
                qm = sum(qcells[(ki, ui)][0][J]) / NC
                ci = cis[(ki, ui, J, 'q')]
                c1 = sum(qcells[(ki, ui)][1]) / NC
                passes = (ci[0] <= 1.0 <= ci[1]) and not (ci[0] <= 0.5 <= ci[1])
                limit_cells.append(dict(k=k, u=US[ui], J=J, q=qm, ci=ci, contains1=ci[0] <= 1 <= ci[1], contains05=ci[0] <= 0.5 <= ci[1], passes=passes))
    mono = {}
    for ki, k in enumerate(KS):
        for J in JS[1:]:
            qs = [sum(qcells[(ki, ui)][0][J]) / NC for ui in range(len(US))]
            violations = sum(1 for i in range(len(US) - 1) if not (qs[i] > qs[i + 1]))
            # Spearman rank correlation between q and u (expected negative if q decreases with u)
            n = len(US)
            ru = [i + 1 for i in range(n)]
            order = sorted(range(n), key=lambda i: qs[i])
            rq = [0] * n
            for rank, i in enumerate(order):
                rq[i] = rank + 1
            mu = sum(ru) / n; mq = sum(rq) / n
            rho = sum((a - mu) * (b - mq) for a, b in zip(ru, rq)) / math.sqrt(sum((a - mu) ** 2 for a in ru) * sum((b - mq) ** 2 for b in rq))
            mono[(k, J)] = dict(qs=qs, violations=violations, spearman=rho, monotone_decreasing=(violations == 0))
    # fit q(u) = q_inf + a*u^b by grid over b, linear LS for (q_inf,a), pooled per (k,J) and all; bootstrap q_inf CI
    bgrid = [0.04 * i for i in range(1, 101)] + [0.5, 1.0, 2.0]
    def fit_power(xs, ys):
        best = None
        for b in bgrid:
            xb = [x ** b for x in xs]
            n = len(xb); mx = sum(xb) / n; my = sum(ys) / n
            sxx = sum((x - mx) ** 2 for x in xb)
            if sxx <= 0:
                continue
            a = sum((x - mx) * (y - my) for x, y in zip(xb, ys)) / sxx
            qi = my - a * mx
            sse = sum((y - (qi + a * x)) ** 2 for x, y in zip(xb, ys))
            if best is None or sse < best[0]:
                best = (sse, b, qi, a)
        return best
    fits = {}
    for ki, k in enumerate(KS):
        for J in JS[1:]:
            ys = [sum(qcells[(ki, ui)][0][J]) / NC for ui in range(len(US))]
            sse, b, qi, a = fit_power(US, ys)
            # bootstrap q_inf by resampling curves
            arr = []
            for idx in boots:
                yb = [sum(qcells[(ki, ui)][0][J][j] for j in idx) / NC for ui in range(len(US))]
                arr.append(fit_power(US, yb)[2])
            arr.sort()
            fits[(k, J)] = dict(qinf=qi, a=a, b=b, sse=sse, qinf_ci=(pct(arr, 0.025), pct(arr, 0.975)))
    # replica sample: curve 0, seed 0, (ki=0,ui=5,J=8), (ki=1,ui=5,J=32), (ki=0,ui=0,J=32), (ki=1,ui=2,J=16)
    rep_specs = [(0, 5, 1), (1, 5, 3), (0, 0, 3), (1, 2, 2)]
    rep_ok = 0
    for ki, ui, ji in rep_specs:
        cur = curves[(KS[ki], 0)]
        fl, ad = replica(cur, ki, ui, ji, 0)
        idx = (((ki * len(US) + ui) * len(JS) + ji) * NC + 0) * NS + 0
        if fl == flags[idx] and ad == adds[idx]:
            rep_ok += 1
    all_limit_pass = all(c['passes'] for c in limit_cells)
    mono_all = all(v['monotone_decreasing'] for v in mono.values())
    # pre-registered refutation clauses (T-2087): smallest-u CIs exclude 1; q stays near 0.5
    # (all smallest-u point estimates in [0.25,0.75]); or q decreases below u=1/64 systematically
    # (at least half of the 12 smallest-u cells below their own series q at u=1/64).
    any_ci_excludes_1 = any(not c['contains1'] for c in limit_cells)
    near05_all = all(0.25 <= c['q'] <= 0.75 for c in limit_cells)
    dip_count = 0
    for ki, k in enumerate(KS):
        for J in JS[1:]:
            q64 = mono[(k, J)]['qs'][3]  # u=1/64 index 3
            for ui in (0, 1):
                qsmall = sum(qcells[(ki, ui)][0][J]) / NC
                if qsmall < q64:
                    dip_count += 1
    dip_majority = dip_count >= 6
    refute_clauses = dict(smallest_u_ci_excludes_1=any_ci_excludes_1, q_stays_near_0_5=near05_all, q_dips_below_u1_64=dip_majority)
    supports = all_limit_pass and mono_all
    if supports:
        verdict = 'supports'
    elif any(refute_clauses.values()):
        verdict = 'refutes'
    else:
        verdict = 'inconclusive'
    ok = (bad == 0 and rep_ok == len(rep_specs))
    print('T-2086/2087 verifier: curves certified=40 rows=%d solved=%d censored=%d bad_flags=%d replica=%d/%d' % (
        NROW, solved_tot, cens_tot, bad, rep_ok, len(rep_specs)))
    print('k u s comp C1/T0 [CI] | q J=8,16,32 [CI]')
    for ki, k in enumerate(KS):
        for ui, u in enumerate(US):
            qv, c1T0, comp, s0 = qcells[(ki, ui)]
            c1 = sum(c1T0) / NC; c1ci = cis[(ki, ui, 0, 'c1')]
            parts = []
            for J in JS[1:]:
                qm = sum(qv[J]) / NC; ci = cis[(ki, ui, J, 'q')]
                parts.append('J%d %.3f[%.2f,%.2f]' % (J, qm, ci[0], ci[1]))
            print('k=%2d u=%-8s s=%4d comp=%.3f C1/T0=%.3f[%.3f,%.3f] | %s' % (k, ('%.6f' % u), s0, comp, c1, c1ci[0], c1ci[1], ' '.join(parts)))
    print('LIMIT CELLS (u=1/512,1/256):')
    for c in limit_cells:
        print('  k=%d u=%-8s J=%2d q=%.3f CI [%.3f,%.3f] contains1=%s contains0.5=%s pass=%s' % (
            c['k'], ('%.6f' % c['u']), c['J'], c['q'], c['ci'][0], c['ci'][1], c['contains1'], c['contains05'], c['passes']))
    print('MONOTONE (q non-increasing as u increases):')
    for (k, J), v in mono.items():
        print('  k=%d J=%2d q=%s violations=%d spearman=%.3f monotone=%s' % (
            k, J, ','.join('%.3f' % x for x in v['qs']), v['violations'], v['spearman'], v['monotone_decreasing']))
    print('POWER FIT q=q_inf+a*u^b:')
    for (k, J), f in fits.items():
        print('  k=%d J=%2d q_inf=%.3f CI [%.3f,%.3f] a=%.3f b=%.3f sse=%.4f' % (k, J, f['qinf'], f['qinf_ci'][0], f['qinf_ci'][1], f['a'], f['b'], f['sse']))
    print('verdict:', verdict, 'supports=', supports, 'refute_clauses=', refute_clauses, 'dip_count(below own q at u=1/64)=', dip_count, '/12')
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r3(x): return round(x, 3)
    def r3l(v): return [round(v[0], 3), round(v[1], 3)]
    final = {
        'task': 'T-2086_T-2087', 'ok': ok, 'curves_certified': 40, 'rows': NROW, 'solved': solved_tot, 'censored_tot': cens_tot,
        'bad_flags': bad, 'replica_ok': rep_ok, 'replica_n': len(rep_specs),
        'completion_by_k_u': {}, 'limit_cells_all_pass': all_limit_pass, 'limit_pass_count': sum(1 for c in limit_cells if c['passes']), 'limit_cells': len(limit_cells),
        'monotone_all_series': mono_all, 'monotone_series_count': sum(1 for v in mono.values() if v['monotone_decreasing']), 'series_count': len(mono),
        'refute_clauses': refute_clauses, 'dip_below_own_q_at_u1_64_count': dip_count,
        'verdict': verdict, 'verifier_seconds': round(time.time() - t0, 2),
    }
    for ki, k in enumerate(KS):
        arr = []
        for ui in range(len(US)):
            qv, c1T0, comp, s0 = qcells[(ki, ui)]
            arr.append([r3(comp), r3(sum(c1T0) / NC), r3l(cis[(ki, ui, 0, 'c1')]),
                        {'J%d' % J: [r3(sum(qv[J]) / NC), r3l(cis[(ki, ui, J, 'q')])] for J in JS[1:]}])
        final['completion_by_k_u']['k%d' % k] = arr
    final['limit_cell_list'] = [{'k': c['k'], 'u': c['u'], 'J': c['J'], 'q': r3(c['q']), 'ci': r3l(c['ci']), 'contains1': c['contains1'], 'contains05': c['contains05'], 'pass': c['passes']} for c in limit_cells]
    final['monotone'] = {'k%d_J%d' % (k, J): {'q': [r3(x) for x in v['qs']], 'violations': v['violations'], 'spearman': r3(v['spearman']), 'monotone': v['monotone_decreasing']} for (k, J), v in mono.items()}
    final['power_fit_qinf'] = {'k%d_J%d' % (k, J): [r3(f['qinf']), r3l(f['qinf_ci']), r3(f['b']), r3(f['a'])] for (k, J), f in fits.items()}
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('completion_by_k_u', None)
        line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('limit_cell_list', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
