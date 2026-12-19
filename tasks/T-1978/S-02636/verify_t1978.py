#!/usr/bin/env python3
"""T-1978 stdlib verifier: recomputes everything from shipped curves + packed rows.
No peer code imported. Reads curves_t1978.json and rows_t1978.bin.lzma.b64 (or rows.bin).
Prints a short human summary and a final compact JSON line under 6 KB."""
import base64, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
MS = [1, 2, 4, 8, 16, 32, 64]
NC = 10
NS = 15
NESC = 2
NROW = NC * NS * len(MS) * NESC
REC = struct.Struct('<BBBBIIIIIIIIHH')
BOOT = 2000
BSEED = 20261219
SEEDBASE = 19782026
CAPMULT = 8


def find(name):
    for d in (HERE, os.getcwd()):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    return name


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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def padd(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def pmul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = padd(R, Q, p, a)
        Q = padd(Q, Q, p, a)
        k >>= 1
    return R


def rec_checksum(rec):
    h = 0xcbf29ce484222325
    for v in rec:
        h = ((h ^ v) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return (h ^ (h >> 32)) & 0xffffffff


def pct(sv, q):
    n = len(sv)
    pos = (n - 1) * q
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sv[lo]
    return sv[lo] + (sv[hi] - sv[lo]) * (pos - lo)


def ols(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    b = sxy / sxx
    a = my - b * mx
    return a, b


def quad(xs, ys):
    # OLS y = a + b x + c x^2 via normal equations (3x3)
    n = len(xs)
    S = [sum(x ** k for x in xs) for k in range(5)]
    T = [sum(y * (x ** k) for x, y in zip(xs, ys)) for k in range(3)]
    A = [[S[i + j] for j in range(3)] + [T[i]] for i in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(3):
            if r != col:
                f = A[r][col]
                A[r] = [A[r][j] - f * A[col][j] for j in range(4)]
    return A[0][3], A[1][3], A[2][3]


def main():
    t0 = time.time()
    doc = json.load(open(find('curves_t1978.json'), encoding='utf-8'))
    curves = doc['curves']
    assert len(curves) == NC
    # certify curves and targets
    for c in curves:
        p, a, b, r = c['p'], c['a'], c['b'], c['r']
        P = tuple(c['P'])
        assert (1 << 35) < r < (1 << 36), 'r bits'
        assert is_prime(p) and is_prime(r), 'primality'
        assert p == 6 * r - 1 and p % 3 == 2, 'p=6r-1, p=2 mod 3 => #E=p+1=6r for y^2=x^3+1'
        assert a == 0 and b == 1, 'curve family'
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0, 'singular'
        assert (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0, 'P on curve'
        assert pmul(r, P, p, a) is None and P != (0, 0), '[r]P'
        assert len(c['targets']) == 64
        assert all(0 < k < r for k in c['targets'])
        # Q_q = [n_q]P must be nonzero (so planted scalars are consistent target points)
        Qs = [pmul(k, P, p, a) for k in c['targets']]
        assert all(q is not None for q in Qs)
    # decode rows
    raw = None
    for nm, dec in (('rows_t1978.bin.lzma.b64', lambda b: lzma.decompress(base64.b64decode(b))), ('rows.bin', lambda b: b)):
        pth = find(nm)
        if os.path.exists(pth):
            raw = dec(open(pth, 'rb').read())
            break
    assert raw is not None and len(raw) == NROW * REC.size, ('rows size', len(raw) if raw else None)
    rows = []
    # order: curve, session, mi, esc
    def parse(i):
        mi, esc, solved, flags, adds, dps, entries, nesc, hall, hinf, huse, chk, capr, degen = REC.unpack_from(raw, i * REC.size)
        return dict(curve=i // (NS * 7 * 2), s=(i // (7 * 2)) % NS, mi=mi, esc=esc, solved=solved, flags=flags,
                    adds=adds, dps=dps, entries=entries, nesc=nesc, hit_all=hall, hit_inf=hinf, hit_use=huse,
                    chk=chk, capr=capr, degen=degen)
    bad_chk = 0; bad_flag = 0; bad_budget = 0; bad_order = 0
    solved_n = 0; recovered_scalars = 0
    for i in range(NROW):
        r = parse(i)
        exp_c = i // (NS * 7 * 2)
        exp_s = (i // (7 * 2)) % NS
        exp_mi = (i // 2) % 7
        exp_esc = i % 2
        if (r['curve'], r['s'], r['mi'], r['esc']) != (exp_c, exp_s, exp_mi, exp_esc):
            bad_order += 1
        m = MS[exp_mi]
        rr = curves[exp_c]['r']
        budget = math.ceil(80.0 * math.sqrt(rr * m)) + 1000
        if r['solved'] == 1:
            solved_n += 1
            recovered_scalars += m
            if r['flags'] != 1:
                bad_flag += 1
            if r['adds'] > budget:
                bad_budget += 1
            chk = rec_checksum(curves[exp_c]['targets'][:m])
            if chk != r['chk']:
                bad_chk += 1
        else:
            if r['flags'] != 0:
                bad_flag += 1
            if r['adds'] != budget + 1:
                bad_budget += 1
        rows.append(r)
    # per-cell aggregates
    # cells[mi][esc] = list of per-curve dicts
    cells = [[[] for _ in range(NESC)] for _ in range(len(MS))]
    for c in range(NC):
        for mi in range(len(MS)):
            for e in range(NESC):
                rs = [rows[((c * NS + s) * 7 + mi) * 2 + e] for s in range(NS)]
                sv = [x for x in rs if x['solved'] == 1]
                cells[mi][e].append(dict(n=len(rs), nsv=len(sv), nns=len(rs) - len(sv),
                                         s_cost=sum(x['adds'] / MS[mi] for x in sv),
                                         s_norm=sum(x['adds'] / MS[mi] / math.sqrt(curves[c]['r']) for x in sv),
                                         s_adds=sum(x['adds'] for x in sv),
                                         s_ha=sum(x['hit_all'] for x in sv), s_hi=sum(x['hit_inf'] for x in sv),
                                         s_hu=sum(x['hit_use'] for x in sv), s_dps=sum(x['dps'] for x in sv),
                                         s_ent=sum(x['entries'] for x in sv), s_nesc=sum(x['nesc'] for x in sv),
                                         capr=sum(x['capr'] for x in rs), degen=sum(x['degen'] for x in rs)))
    # cell summary
    summary = {}
    for mi, m in enumerate(MS):
        for e in range(NESC):
            cc = cells[mi][e]
            tot = sum(x['n'] for x in cc); sv = sum(x['nsv'] for x in cc)
            sm = [k for k in ('s_cost', 's_norm', 's_adds', 's_ha', 's_hi', 's_hu', 's_dps', 's_ent', 's_nesc')]
            vals = {k: sum(x[k] for x in cc) for k in sm}
            mean_cost = vals['s_cost'] / sv if sv else float('nan')
            summary[(mi, e)] = dict(m=m, esc=e, n=tot, solved=sv, nonsolving=tot - sv,
                                    mean_adds=vals['s_adds'] / sv if sv else float('nan'),
                                    per_target=mean_cost,
                                    norm_cost=vals['s_norm'] / sv if sv else float('nan'),
                                    hit_all=vals['s_ha'] / sv if sv else float('nan'),
                                    hit_inf=vals['s_hi'] / sv if sv else float('nan'),
                                    hit_use=vals['s_hu'] / sv if sv else float('nan'),
                                    dps=vals['s_dps'] / sv if sv else float('nan'),
                                    entries=vals['s_ent'] / sv if sv else float('nan'),
                                    nesc=vals['s_nesc'] / sv if sv else float('nan'),
                                    capr=sum(x['capr'] for x in cc), degen=sum(x['degen'] for x in cc))

    # bootstrap resample indices over curves (shared across all fits)
    rng = random.Random(BSEED)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    logm = [math.log(m) for m in MS]
    xlo = [math.log(m) for m in MS[:4]]
    xhi = [math.log(m) for m in MS[4:]]
    xhi2 = [math.log(m) for m in MS[3:]]

    def fit_escape(e, idx=None):
        if idx is None:
            cc = [cells[mi][e] for mi in range(len(MS))]
        else:
            cc = [[cells[mi][e][j] for j in idx] for mi in range(len(MS))]
        costs = []
        for mi in range(len(MS)):
            nsv = sum(x['nsv'] for x in cc[mi])
            sc = sum(x['s_cost'] for x in cc[mi])
            costs.append(sc / nsv if nsv > 0 else float('nan'))
        ly = [math.log(c) for c in costs]
        _, beta = ols(logm, ly)
        a, b1, b2 = quad(logm, ly)
        _, blo = ols(xlo, ly[:4])
        _, bhi = ols(xhi, ly[4:])
        _, bhi2 = ols(xhi2, ly[3:])
        return dict(costs=costs, beta=beta, q_b1=b1, q_b2=b2, beta_low=blo, beta_high=bhi, beta_high4=bhi2,
                    ratio64=costs[6] / costs[0], implied=math.log(costs[6] / costs[0], 2) / 6.0)

    fits = {}
    for e in range(NESC):
        base = fit_escape(e)
        bs = dict(beta=[], q_b2=[], beta_low=[], beta_high=[], beta_high4=[], ratio64=[])
        for idx in boots:
            f = fit_escape(e, idx)
            for k in bs:
                bs[k].append(f[k])
        cis = {}
        for k, arr in bs.items():
            arr.sort()
            cis[k] = [pct(arr, 0.025), pct(arr, 0.975)]
        base['ci'] = cis
        fits[e] = base
    # pooled slope (both escapes pooled, secondary)
    def fit_pooled(idx=None):
        costs = []
        for mi, m in enumerate(MS):
            tot = 0.0; ns = 0
            for e in range(NESC):
                cc = cells[mi][e] if idx is None else [cells[mi][e][j] for j in idx]
                tot += sum(x['s_cost'] for x in cc); ns += sum(x['nsv'] for x in cc)
            costs.append(tot / ns if ns else float('nan'))
        ly = [math.log(c) for c in costs]
        _, beta = ols(logm, ly)
        return beta, costs
    pooled_beta, pooled_costs = fit_pooled()
    pb = []
    for idx in boots:
        b, _ = fit_pooled(idx)
        pb.append(b)
    pb.sort()
    pooled_ci = [pct(pb, 0.025), pct(pb, 0.975)]
    # informative-hit ratios random/index+1
    hi_ratio = []
    for mi in range(len(MS)):
        a = summary[(mi, 0)]['hit_inf']; b = summary[(mi, 1)]['hit_inf']
        hi_ratio.append(b / a if a > 0 else float('nan'))
    # verdict flags
    flags = {
        'curves_certified': NC,
        'rows': NROW,
        'bad_order': bad_order,
        'bad_solved_flag': bad_flag,
        'bad_rec_checksum': bad_chk,
        'bad_budget': bad_budget,
        'solved_total': solved_n,
        'nonsolving_total': NROW - solved_n,
        'cap_restarts_total': sum(summary[(mi, e)]['capr'] for mi in range(len(MS)) for e in range(NESC)),
        'degenerate_total': sum(summary[(mi, e)]['degen'] for mi in range(len(MS)) for e in range(NESC)),
    }
    flags['ok'] = (bad_order == 0 and bad_flag == 0 and bad_chk == 0 and bad_budget == 0 and solved_n + (NROW - solved_n) == NROW)
    flags['ci_contains_minus_half'] = {('index_plus1' if e == 0 else 'random'): bool(fits[e]['ci']['beta'][0] <= -0.5 <= fits[e]['ci']['beta'][1]) for e in range(NESC)}
    flags['bend_b2_ci_excludes_zero'] = {('index_plus1' if e == 0 else 'random'): bool(fits[e]['ci']['q_b2'][0] > 0 or fits[e]['ci']['q_b2'][1] < 0) for e in range(NESC)}

    # print cells
    print('T-1978 verifier: curves certified=%d rows=%d solved=%d nonsolving=%d bad_order=%d bad_flag=%d bad_chk=%d bad_budget=%d' % (
        NC, NROW, solved_n, NROW - solved_n, bad_order, bad_flag, bad_chk, bad_budget))
    print('m esc solved nonsolv  mean_adds  per_target  per_target/sqrt(r)  hit_all  hit_inf  hit_use  capr degen')
    for mi, m in enumerate(MS):
        for e in range(NESC):
            s = summary[(mi, e)]
            print('%2d %3d %4d %5d %10.1f %11.2f %14.4f %10.2f %8.2f %8.2f %5d %5d' % (
                m, e, s['solved'], s['nonsolving'], s['mean_adds'], s['per_target'], s['norm_cost'], s['hit_all'], s['hit_inf'], s['hit_use'], s['capr'], s['degen']))
    print('informative hit ratio random/index+1 per m:', ' '.join('%d:%.3f' % (MS[mi], hi_ratio[mi]) for mi in range(len(MS))))
    for e in range(NESC):
        f = fits[e]
        nm = 'index+1' if e == 0 else 'random'
        print('%s: slope beta=%.4f CI [%.4f, %.4f]; quad b1=%.4f b2=%.4f CI b2 [%.4f, %.4f]; piecewise low=%.4f high=%.4f high4=%.4f; ratio64=%.4f CI [%.4f, %.4f]; implied=%.4f' % (
            nm, f['beta'], f['ci']['beta'][0], f['ci']['beta'][1], f['q_b1'], f['q_b2'], f['ci']['q_b2'][0], f['ci']['q_b2'][1],
            f['beta_low'], f['beta_high'], f['beta_high4'], f['ratio64'], f['ci']['ratio64'][0], f['ci']['ratio64'][1], f['implied']))
    print('pooled beta=%.4f CI [%.4f, %.4f]' % (pooled_beta, pooled_ci[0], pooled_ci[1]))
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r4(x):
        return [round(x[0], 4), round(x[1], 4)]
    final = {
        'task': 'T-1978', 'ok': flags['ok'], 'curves_certified': NC, 'rows': NROW,
        'solved_total': solved_n, 'nonsolving_total': NROW - solved_n, 'recovered_scalars': recovered_scalars,
        'cap_definition': 'max non-DP steps since last DP/start = 8*ceil(sqrt(r)), independent of m',
        'bad_order': bad_order, 'bad_solved_flag': bad_flag, 'bad_rec_checksum': bad_chk, 'bad_budget': bad_budget,
        'cap_restarts_total': flags['cap_restarts_total'], 'degenerate_total': flags['degenerate_total'],
        'escape': {},
        'pooled': {'beta': round(pooled_beta, 4), 'beta_ci': r4(pooled_ci)},
        'hit_inf_ratio_random_over_index1': [round(x, 3) for x in hi_ratio],
        'ci_contains_minus_half': flags['ci_contains_minus_half'],
        'bend_b2_ci_excludes_zero': flags['bend_b2_ci_excludes_zero'],
        'verifier_seconds': round(time.time() - t0, 2),
    }
    for e in range(NESC):
        f = fits[e]
        nm = 'index_plus1' if e == 0 else 'random'
        final['escape'][nm] = {
            'slope_beta': round(f['beta'], 4), 'slope_ci': r4(f['ci']['beta']),
            'quad_b1': round(f['q_b1'], 4), 'quad_b2': round(f['q_b2'], 4), 'quad_b2_ci': r4(f['ci']['q_b2']),
            'piecewise': {'low_1_8': round(f['beta_low'], 4), 'ci_low': r4(f['ci']['beta_low']),
                          'high_16_64': round(f['beta_high'], 4), 'ci_high': r4(f['ci']['beta_high']),
                          'high_8_64': round(f['beta_high4'], 4), 'ci_high4': r4(f['ci']['beta_high4'])},
            'ratio_c64_over_c1': round(f['ratio64'], 4), 'ratio_ci': r4(f['ci']['ratio64']),
            'implied_exponent': round(f['implied'], 4),
            'costs_per_target': [round(c, 2) for c in f['costs']],
        }
    final['cells'] = {}
    for mi, m in enumerate(MS):
        row = []
        for e in range(NESC):
            s = summary[(mi, e)]
            row.append([s['solved'], s['nonsolving'], round(s['per_target'], 2), round(s['hit_all'], 2), round(s['hit_inf'], 2), round(s['hit_use'], 2), s['capr'], s['degen']])
        final['cells'][str(m)] = row
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('cells', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if flags['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
