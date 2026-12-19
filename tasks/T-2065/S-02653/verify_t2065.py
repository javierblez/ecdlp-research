#!/usr/bin/env python3
"""T-2065 stdlib verifier: recomputes every slope, bend, hit mean and J/W verdict
from shipped curves + packed rows (6300 rows = 3 arms x 10 curves x 15 sessions x 7 m x 2 escapes).
No peer code imported. Final stdout line is a JSON object under 6 KB."""
import base64, hashlib, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
MS = [1, 2, 4, 8, 16, 32, 64]
NC = 10
NS = 15
NESC = 2
ARMS = [(256, 128), (1024, 128), (256, 256)]
ARMNAMES = ['A0_J256_W128', 'A1_J1024_W128', 'A2_J256_W256']
NROW = len(ARMS) * NC * NS * len(MS) * NESC
REC = struct.Struct('<BBBBIIIIIIIIHH')
BOOT = 2000
BSEED = 20261219
BASE_SHA = '2efa5154236cd7c24663767b4ffc0caa9351682d6e1e1bbe992e5da7a7b37798'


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


def padd(P, Q, p):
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


def pmul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = padd(R, Q, p)
        Q = padd(Q, Q, p)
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
    return my - b * mx, b


def quad(xs, ys):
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
    for c in curves:
        p, a, b, r = c['p'], c['a'], c['b'], c['r']
        P = tuple(c['P'])
        assert (1 << 35) < r < (1 << 36), 'r bits'
        assert is_prime(p) and is_prime(r), 'primality'
        assert p == 6 * r - 1 and p % 3 == 2 and a == 0 and b == 1, 'family'
        assert (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0, 'P on curve'
        assert pmul(r, P, p) is None and P != (0, 0), '[r]P'
        assert len(c['targets']) == 64 and all(0 < k < r for k in c['targets'])
    # rows
    raw = None
    for nm, dec in (('rows_t2065.bin.lzma.b64', lambda b: lzma.decompress(base64.b64decode(b))), ('rows.bin', lambda b: b)):
        pth = find(nm)
        if os.path.exists(pth):
            raw = dec(open(pth, 'rb').read())
            break
    assert raw is not None and len(raw) == NROW * REC.size, ('rows size', len(raw) if raw else None)
    base_sha = hashlib.sha256(raw[:2100 * REC.size]).hexdigest()
    rows = []
    bad_order = bad_flag = bad_chk = bad_budget = 0
    solved_n = recovered = 0
    for i in range(NROW):
        mi, esc, solved, flags, adds, dps, entries, nesc, hall, hinf, huse, chk, capr, degen = REC.unpack_from(raw, i * REC.size)
        arm = i // (NC * NS * 7 * 2)
        rem = i % (NC * NS * 7 * 2)
        c = rem // (NS * 7 * 2)
        s = (rem // (7 * 2)) % NS
        exp_mi = (rem // 2) % 7
        exp_esc = rem % 2
        if (mi, esc) != (exp_mi, exp_esc):
            bad_order += 1
        m = MS[mi]
        rr = curves[c]['r']
        budget = math.ceil(80.0 * math.sqrt(rr * m)) + 1000
        if solved == 1:
            solved_n += 1
            recovered += m
            if flags != 1:
                bad_flag += 1
            if adds > budget:
                bad_budget += 1
            if rec_checksum(curves[c]['targets'][:m]) != chk:
                bad_chk += 1
        else:
            if flags != 0:
                bad_flag += 1
            if adds != budget + 1:
                bad_budget += 1
        rows.append(dict(arm=arm, c=c, s=s, mi=mi, esc=esc, solved=solved, adds=adds, dps=dps, entries=entries,
                         nesc=nesc, hit_all=hall, hit_inf=hinf, hit_use=huse, capr=capr, degen=degen))
    # cells[arm][mi][esc][curve] aggregates
    cells = [[[[dict(n=0, nsv=0, s_cost=0.0) for _ in range(NC)] for _ in range(NESC)] for _ in range(len(MS))] for _ in range(len(ARMS))]
    hits = [[[[dict(hall=0.0, hinf=0.0, huse=0.0, n=0) for _ in range(NC)] for _ in range(NESC)] for _ in range(len(MS))] for _ in range(len(ARMS))]
    tot_ns = [[0] * NESC for _ in range(len(ARMS))]
    tot_capr = [[0] * NESC for _ in range(len(ARMS))]
    tot_degen = [[0] * NESC for _ in range(len(ARMS))]
    for r in rows:
        a, mi, e, c = r['arm'], r['mi'], r['esc'], r['c']
        d = cells[a][mi][e][c]
        d['n'] += 1
        if r['solved'] == 1:
            d['nsv'] += 1
            d['s_cost'] += r['adds'] / MS[mi]
            h = hits[a][mi][e][c]
            h['hall'] += r['hit_all']; h['hinf'] += r['hit_inf']; h['huse'] += r['hit_use']; h['n'] += 1
        else:
            tot_ns[a][e] += 1
        tot_capr[a][e] += r['capr']; tot_degen[a][e] += r['degen']
    summary = {}
    for a in range(len(ARMS)):
        for mi, m in enumerate(MS):
            for e in range(NESC):
                n = sum(cells[a][mi][e][c]['n'] for c in range(NC))
                nsv = sum(cells[a][mi][e][c]['nsv'] for c in range(NC))
                sc = sum(cells[a][mi][e][c]['s_cost'] for c in range(NC))
                ht = [sum(hits[a][mi][e][c][k] for c in range(NC)) for k in ('hall', 'hinf', 'huse')]
                hn = sum(hits[a][mi][e][c]['n'] for c in range(NC))
                summary[(a, mi, e)] = dict(n=n, nsv=nsv, nns=n - nsv, cost=sc / nsv if nsv else float('nan'),
                                           hall=ht[0] / hn if hn else float('nan'), hinf=ht[1] / hn if hn else float('nan'),
                                           huse=ht[2] / hn if hn else float('nan'))
    logm = [math.log(m) for m in MS]
    xlo = logm[:4]; xhi = logm[4:]; xhi2 = logm[3:]
    rng = random.Random(BSEED)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]

    def fit_curve(a, e, idx):
        # returns costs[mi] averaged over resampled curves
        costs = []
        for mi in range(len(MS)):
            if idx is None:
                cc = cells[a][mi][e]
            else:
                cc = [cells[a][mi][e][j] for j in idx]
            nsv = sum(x['nsv'] for x in cc)
            sc = sum(x['s_cost'] for x in cc)
            costs.append(sc / nsv if nsv else float('nan'))
        ly = [math.log(v) for v in costs]
        _, beta = ols(logm, ly)
        _, b1, b2 = quad(logm, ly)
        _, blo = ols(xlo, ly[:4])
        _, bhi = ols(xhi, ly[4:])
        _, bhi2 = ols(xhi2, ly[3:])
        return dict(costs=costs, beta=beta, b2=b2, b1=b1, low=blo, high=bhi, high4=bhi2, ratio=costs[6] / costs[0])

    fits = {}
    for a in range(len(ARMS)):
        for e in range(NESC):
            base = fit_curve(a, e, None)
            arrs = {k: [] for k in ('beta', 'b2', 'low', 'high', 'high4', 'ratio')}
            for idx in boots:
                f = fit_curve(a, e, idx)
                for k in arrs:
                    arrs[k].append(f[k])
            ci = {}
            for k, arr in arrs.items():
                arr.sort(); ci[k] = [pct(arr, 0.025), pct(arr, 0.975)]
            base['ci'] = ci
            fits[(a, e)] = base
    # paired differences A1-A0 and A2-A0 for high slope and b2
    def fit_diff(a, b, e, idx, key):
        # returns f(a,idx)[key]-f(b,idx)[key]
        res = []
        for r_i in range(BOOT):
            aa = fit_curve(a, e, boots[r_i]); bb = fit_curve(b, e, boots[r_i])
            res.append(aa[key] - bb[key])
        res.sort()
        return [pct(res, 0.025), pct(res, 0.975)]
    diffs = {}
    for (a, b, tag) in ((1, 0, 'J1024_minus_J256'), (2, 0, 'W256_minus_W128')):
        for e in range(NESC):
            for key in ('high', 'b2', 'beta', 'low'):
                diffs[(tag, e, key)] = fit_diff(a, b, e, None, key)
    nm = ['index_plus1', 'random']
    # verdict flags
    a0_hinf = summary[(0, 6, 0)]['hinf']; a1_hinf = summary[(1, 6, 0)]['hinf']
    comp = {
        'a_random_high_le_-0.45': fits[(1, 1)]['high'] <= -0.45,
        'b_index1_high_le_-0.295': fits[(1, 0)]['high'] <= -0.295,
        'c_b2_drop_ge_0.02_both_nonoverlap': all((fits[(0, e)]['b2'] - fits[(1, e)]['b2'] >= 0.02) and
                                                  (fits[(1, e)]['ci']['b2'][1] < fits[(0, e)]['ci']['b2'][0]) for e in range(NESC)),
        'd_hit_inf_m64_index1_le_third': a1_hinf <= a0_hinf / 3.0,
    }
    slopes_within_003 = all(abs(fits[(1, e)]['high'] - fits[(0, e)]['high']) <= 0.03 for e in range(NESC))
    b2_both_excl0 = all(not (fits[(1, e)]['ci']['b2'][0] <= 0 <= fits[(1, e)]['ci']['b2'][1]) for e in range(NESC))
    no_hit_reduction = a1_hinf > 0.5 * a0_hinf
    if all(comp.values()):
        Jverdict = 'supports'
    elif slopes_within_003 or (b2_both_excl0 and no_hit_reduction):
        Jverdict = 'refutes'
    else:
        Jverdict = 'partial_inconclusive'
    w_supported = any(abs(fits[(2, e)]['high'] - fits[(0, e)]['high']) >= 0.05 for e in range(NESC))
    Wverdict = 'walker_count_driver_supported' if w_supported else 'walker_count_driver_not_supported'
    ok = (bad_order == 0 and bad_flag == 0 and bad_chk == 0 and bad_budget == 0 and base_sha == BASE_SHA)

    # human table
    print('T-2065 verifier: curves certified=%d rows=%d solved=%d nonsolving=%d bad_order=%d bad_flag=%d bad_chk=%d bad_budget=%d base_arm0_sha_match=%s' % (
        NC, NROW, solved_n, NROW - solved_n, bad_order, bad_flag, bad_chk, bad_budget, base_sha == BASE_SHA))
    for a in range(len(ARMS)):
        print('=== arm %s (J=%d,W=%d) ===' % (ARMNAMES[a], ARMS[a][0], ARMS[a][1]))
        print(' m esc solved nonsolv  per_target  hit_all  hit_inf  hit_use')
        for mi, m in enumerate(MS):
            for e in range(NESC):
                s = summary[(a, mi, e)]
                print('%2d %3d %4d %5d %11.2f %8.2f %8.2f %8.2f' % (m, e, s['nsv'], s['nns'], s['cost'], s['hall'], s['hinf'], s['huse']))
        for e in range(NESC):
            f = fits[(a, e)]
            print('  %s: beta=%.4f CI [%.4f,%.4f] b2=%.4f CI [%.4f,%.4f] low=%.4f high=%.4f high4=%.4f ratio=%.4f implied=%.4f contains_-0.5=%s' % (
                nm[e], f['beta'], f['ci']['beta'][0], f['ci']['beta'][1], f['b2'], f['ci']['b2'][0], f['ci']['b2'][1],
                f['low'], f['high'], f['high4'], f['ratio'], math.log(f['ratio'], 2) / 6.0, f['ci']['beta'][0] <= -0.5 <= f['ci']['beta'][1]))
    print('J verdict:', Jverdict, comp, 'slopes_within_003', slopes_within_003, 'b2_both_excl0', b2_both_excl0, 'no_hit_reduction', no_hit_reduction)
    print('W verdict:', Wverdict)
    print('diffs J1024-J256 high slopes:', [round(diffs[('J1024_minus_J256', e, 'high')][0], 4) for e in range(NESC)], [round(diffs[('J1024_minus_J256', e, 'high')][1], 4) for e in range(NESC)])
    print('diffs J1024-J256 b2:', [round(diffs[('J1024_minus_J256', e, 'b2')][0], 4) for e in range(NESC)], [round(diffs[('J1024_minus_J256', e, 'b2')][1], 4) for e in range(NESC)])
    print('diffs W256-W128 high slopes:', [round(diffs[('W256_minus_W128', e, 'high')][0], 4) for e in range(NESC)], [round(diffs[('W256_minus_W128', e, 'high')][1], 4) for e in range(NESC)])
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r4(x): return round(x, 4)
    def r4l(v): return [round(v[0], 4), round(v[1], 4)]
    final = {
        'task': 'T-2065', 'ok': ok, 'curves_certified': NC, 'rows': NROW, 'solved_total': solved_n,
        'nonsolving_total': NROW - solved_n, 'recovered_scalars': recovered, 'bad_order': bad_order,
        'bad_solved_flag': bad_flag, 'bad_rec_checksum': bad_chk, 'bad_budget': bad_budget,
        'base_arm0_sha256': base_sha, 'base_arm0_sha_match': base_sha == BASE_SHA,
        'arms': {},
        'J_verdict': Jverdict, 'J_components': comp,
        'J_refute_clauses': {'slopes_within_003_both': slopes_within_003, 'b2_both_exclude0': b2_both_excl0, 'no_hit_reduction': no_hit_reduction},
        'W_verdict': Wverdict,
        'J_minus_base_high_slope_CI': {nm[e]: r4l(diffs[('J1024_minus_J256', e, 'high')]) for e in range(NESC)},
        'J_minus_base_b2_CI': {nm[e]: r4l(diffs[('J1024_minus_J256', e, 'b2')]) for e in range(NESC)},
        'W_minus_base_high_slope_CI': {nm[e]: r4l(diffs[('W256_minus_W128', e, 'high')]) for e in range(NESC)},
        'W_minus_base_b2_CI': {nm[e]: r4l(diffs[('W256_minus_W128', e, 'b2')]) for e in range(NESC)},
        'verifier_seconds': round(time.time() - t0, 2),
    }
    for a in range(len(ARMS)):
        d = {}
        for e in range(NESC):
            f = fits[(a, e)]
            d[nm[e]] = {
                'beta': r4(f['beta']), 'beta_ci': r4l(f['ci']['beta']), 'contains_minus_half': f['ci']['beta'][0] <= -0.5 <= f['ci']['beta'][1],
                'b2': r4(f['b2']), 'b2_ci': r4l(f['ci']['b2']), 'b2_excludes_zero': not (f['ci']['b2'][0] <= 0 <= f['ci']['b2'][1]),
                'low': r4(f['low']), 'low_ci': r4l(f['ci']['low']), 'high': r4(f['high']), 'high_ci': r4l(f['ci']['high']),
                'high4': r4(f['high4']), 'high4_ci': r4l(f['ci']['high4']),
                'ratio': r4(f['ratio']), 'ratio_ci': r4l(f['ci']['ratio']), 'implied': r4(math.log(f['ratio'], 2) / 6.0),
                'costs': [round(c, 2) for c in f['costs']],
                'hit_inf_m64': round(summary[(a, 6, e)]['hinf'], 2), 'nonsolving': tot_ns[a][e], 'cap_restarts': tot_capr[a][e], 'degenerate': tot_degen[a][e],
            }
        final['arms'][ARMNAMES[a]] = d
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        for a in final['arms'].values():
            for e in a.values():
                e.pop('costs', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
