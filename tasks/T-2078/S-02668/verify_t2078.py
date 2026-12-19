#!/usr/bin/env python3
"""T-2078 stdlib verifier: certifies 5 curves, decodes 9600 packed rows, re-derives each
planted scalar and verifies [krec]P = Q for every solved row, recomputes all cell axes,
free-intercept and through-origin end-game fits, alpha/gamma with curve-cluster bootstrap
CIs and pairwise alpha differences across J and capmult, plus verdict flags.
Final stdout line is a JSON object under 6 KB. No peer code imported."""
import base64, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
NC = 5
NSOLVE = 40
JL = [64, 1024]
CL = [2, 4]
DBL = [10, 12, 14]
WL = [1, 4, 16, 64]
NROW = len(JL) * len(CL) * len(DBL) * len(WL) * NC * NSOLVE
REC = struct.Struct('<BIIIIII')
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


def seedof(j, cap, db, w, c, s):
    x = 0x2078
    x ^= (j * 0x9E3779B97F4A7C15) & M64
    x ^= (cap * 0xBF58476D1CE4E5B9) & M64
    x ^= (db * 0x94D049BB133111EB) & M64
    x ^= (w * 0xD6E8FEB86659FD93) & M64
    x ^= ((c + 1) * 0xA0761D6478BD642F) & M64
    x ^= ((s + 1) * 0xE7037ED1A0B428DB) & M64
    return mix64(x & M64)


def planted_n(j, cap, db, w, c, s, r):
    st = seedof(j, cap, db, w, c, s)
    st = (st + G) & M64
    z = st
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    z = z ^ (z >> 31)
    return 1 + (z % (r - 1))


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


def fit_alpha(Dmap, form):
    # Dmap[(w, db)] = D value; returns b per w, alpha, gamma, residual diagnostics
    bs = []
    xs_logw = [math.log(w) for w in WL]
    for w in WL:
        xs = [float(1 << db) for db in DBL]
        ys = [Dmap[(w, db)] for db in DBL]
        if form == 'origin':
            b = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs)
            a = 0.0
        else:
            n = len(xs)
            mx = sum(xs) / n
            my = sum(ys) / n
            sxx = sum((x - mx) ** 2 for x in xs)
            sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
            b = sxy / sxx
            a = my - b * mx
        bs.append(b)
    ly = [math.log(b) for b in bs]
    n = len(xs_logw)
    mx = sum(xs_logw) / n
    my = sum(ly) / n
    sxx = sum((x - mx) ** 2 for x in xs_logw)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs_logw, ly))
    slope = sxy / sxx
    inter = my - slope * mx
    # residuals over (w,db) fits
    maxres = 0.0
    allres = []
    for iw, w in enumerate(WL):
        xs = [float(1 << db) for db in DBL]
        ys = [Dmap[(w, db)] for db in DBL]
        if form == 'origin':
            pred = [bs[iw] * x for x in xs]
            resid = [y - p for y, p in zip(ys, pred)]
        else:
            n2 = len(xs); mx2 = sum(xs) / n2; my2 = sum(ys) / n2
            a = my2 - bs[iw] * mx2
            pred = [a + bs[iw] * x for x in xs]
            resid = [y - p for y, p in zip(ys, pred)]
        maxres = max(maxres, max(abs(r) for r in resid))
        allres.extend(resid)
    rms = math.sqrt(sum(r * r for r in allres) / len(allres))
    meanres = sum(allres) / len(allres)
    return dict(bs=bs, alpha=1.0 + slope, gamma=slope, maxres=maxres, rms=rms, meanres=meanres)


def main():
    t0 = time.time()
    doc = json.load(open(find('curves_t2078.json'), encoding='utf-8'))
    curves = doc['curves']
    assert len(curves) == NC
    for c in curves:
        p, r, b = c['p'], c['r'], c['b']
        P = (c['px'], c['py'])
        assert is_prime(p) and is_prime(r), 'prime'
        assert p == (1 << 32) - c['c'], 'p=2^32-c'
        assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0, 'P on curve'
        assert pmul(r, P, p, b) is None, '[r]P'
        assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2, 'Hasse'
        sq = math.sqrt(r)
        for db, tgt in ((10, 1 / 64), (12, 1 / 16), (14, 1 / 4)):
            assert abs(math.log2((1 << db) / sq) - math.log2(tgt)) <= 0.25, 'psi match'
    raw = None
    for nm, dec in (('rows_t2078.bin.lzma.b64', lambda x: lzma.decompress(base64.b64decode(x))), ('rows.bin', lambda x: x)):
        pth = find(nm)
        if os.path.exists(pth):
            raw = dec(open(pth, 'rb').read())
            break
    assert raw is not None and len(raw) == NROW * REC.size, ('rows size', len(raw) if raw else None)
    # decode and verify every row
    rows = []
    bad_flag = bad_scalar = bad_inv = 0
    T0s = [math.sqrt(math.pi * c['r'] / 2.0) for c in curves]
    # cells[(j,cap,db,w,curve)] list of rows
    cells = {}
    idx = 0
    for ji, J in enumerate(JL):
        for ci, capm in enumerate(CL):
            for di, db in enumerate(DBL):
                for wi, w in enumerate(WL):
                    for cu, cur in enumerate(curves):
                        lst = []
                        for si in range(NSOLVE):
                            fl, adds, rounds, entries, useless, capped, krec = REC.unpack_from(raw, idx * REC.size)
                            idx += 1
                            if fl != 3:
                                bad_flag += 1
                            n = planted_n(J, capm, db, w, cu, si, cur['r'])
                            P = (cur['px'], cur['py'])
                            p = cur['p']; b = cur['b']; r = cur['r']
                            if krec != n:
                                bad_scalar += 1
                            else:
                                kp = pmul(krec, P, p, b)
                                qp = pmul(n, P, p, b)
                                if kp is None or qp is None or kp != qp:
                                    bad_scalar += 1
                            if adds < rounds or adds > w * rounds or rounds < 1 or entries < 1:
                                bad_inv += 1
                            if useless > entries + 1 or capped > adds:
                                bad_inv += 1
                            lst.append((adds, rounds, entries, useless, capped, krec))
                        cells[(J, capm, db, w, cu)] = lst
    ver = (bad_flag == 0 and bad_scalar == 0 and bad_inv == 0)
    # per-cell stats and per-curve D
    cellsum = {}
    Dcur = {}
    axis = {}
    for J in JL:
        for capm in CL:
            for db in DBL:
                for w in WL:
                    adds_c = []; rnd_c = []; D_c = []; ent_c = []; pk_c = []; cp_c = []; us_c = []
                    for cu in range(NC):
                        lst = cells[(J, capm, db, w, cu)]
                        a_c = sum(x[0] for x in lst) / NSOLVE
                        rd_c = sum(x[1] for x in lst) / NSOLVE
                        em_c = sum(x[2] for x in lst) / NSOLVE
                        pk = max(x[2] for x in lst)
                        adds_c.append(a_c); rnd_c.append(rd_c); ent_c.append(em_c); pk_c.append(pk)
                        cp_c.append(sum(x[4] for x in lst)); us_c.append(sum(x[3] for x in lst))
                        D_c.append(rd_c - T0s[cu] / w)
                    Dcur[(J, capm, db, w)] = D_c
                    axis[(J, capm, db, w)] = dict(adds=adds_c, rounds=rnd_c, entries=ent_c, peak=pk_c,
                                                  capped=cp_c, useless=us_c, D=D_c, w=w)
                    m_adds = sum(adds_c) / NC; m_rnd = sum(rnd_c) / NC; m_D = sum(D_c) / NC
                    cellsum[(J, capm, db, w)] = dict(adds=m_adds, rounds=m_rnd, entries=sum(ent_c) / NC, peak=max(pk_c),
                                                     useless=sum(us_c), capped=sum(cp_c), cap_frac=sum(cp_c) / (NC * NSOLVE * m_adds) if m_adds else 0.0,
                                                     D=m_D, eg_share_rnd=m_D / m_rnd if m_rnd else float('nan'),
                                                     eg_share_work=w * m_D / m_adds if m_adds else float('nan'))
    # bootstrap CIs for every cell axis
    rng0 = random.Random(BSEED)
    boot0 = [[rng0.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    cell_ci = {}
    for key, ax in axis.items():
        w = ax['w']
        vals = {'adds': [], 'rounds': [], 'entries': [], 'peak': [], 'capped': [], 'useless': [], 'capfrac': [], 'egrnd': [], 'egwork': []}
        for bi in boot0:
            ba = sum(ax['adds'][j] for j in bi) / NC
            br = sum(ax['rounds'][j] for j in bi) / NC
            be = sum(ax['entries'][j] for j in bi) / NC
            bp = max(ax['peak'][j] for j in bi)
            bc = sum(ax['capped'][j] for j in bi)
            bu = sum(ax['useless'][j] for j in bi)
            bD = sum(ax['D'][j] for j in bi) / NC
            vals['adds'].append(ba); vals['rounds'].append(br); vals['entries'].append(be); vals['peak'].append(bp)
            vals['capped'].append(bc); vals['useless'].append(bu)
            vals['capfrac'].append(bc / (NC * NSOLVE * ba) if ba else 0.0)
            vals['egrnd'].append(bD / br if br else 0.0)
            vals['egwork'].append(w * bD / ba if ba else 0.0)
        for k, arr in vals.items():
            arr.sort()
        cell_ci[key] = {k: (pct(v, 0.025), pct(v, 0.975)) for k, v in vals.items()}
    # point fits
    combos = [(J, capm) for J in JL for capm in CL]
    point = {}
    for combo in combos:
        J, capm = combo
        for form in ('free', 'origin'):
            Dmap = {(w, db): sum(Dcur[(J, capm, db, w)]) / NC for w in WL for db in DBL}
            point[(combo, form)] = fit_alpha(Dmap, form)
    # bootstrap over curves (5 curves, resample 5 with replacement)
    rng = random.Random(BSEED)
    boots = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    boot_alpha = {(combo, form): [] for combo in combos for form in ('free', 'origin')}
    boot_b = {(combo, form, w): [] for combo in combos for form in ('free', 'origin') for w in WL}
    boot_res = {(combo, form): {'rms': [], 'maxabs': [], 'mean': []} for combo in combos for form in ('free', 'origin')}
    for comb_i, combo in enumerate(combos):
        J, capm = combo
        Dc = {(w, db): Dcur[(J, capm, db, w)] for w in WL for db in DBL}
        for form in ('free', 'origin'):
            for bi in boots:
                Dmap = {}
                for w in WL:
                    for db in DBL:
                        Dmap[(w, db)] = sum(Dc[(w, db)][j] for j in bi) / NC
                f = fit_alpha(Dmap, form)
                boot_alpha[(combo, form)].append(f['alpha'])
                boot_res[(combo, form)]['rms'].append(f['rms'])
                boot_res[(combo, form)]['maxabs'].append(f['maxres'])
                boot_res[(combo, form)]['mean'].append(f['meanres'])
                for iw, w in enumerate(WL):
                    boot_b[(combo, form, w)].append(f['bs'][iw])
    # NOTE: keep boot_alpha / boot_b / boot_res in resample order for paired differences;
    # sort copies only for marginal percentile CIs.
    cis = {}
    for key, arr in boot_alpha.items():
        s = sorted(arr)
        cis[key] = (pct(s, 0.025), pct(s, 0.975))
    bcis = {}
    for key, arr in boot_b.items():
        s = sorted(arr)
        bcis[key] = (pct(s, 0.025), pct(s, 0.975))
    resc = {}
    for key, d in boot_res.items():
        resc[key] = {m: (pct(sorted(arr), 0.025), pct(sorted(arr), 0.975)) for m, arr in d.items()}
    # pairwise alpha differences
    pairs = []
    for i in range(len(combos)):
        for j in range(i + 1, len(combos)):
            pairs.append((combos[i], combos[j]))
    diffs = {}
    for form in ('free', 'origin'):
        for A, B in pairs:
            arrA = boot_alpha[(A, form)]
            arrB = boot_alpha[(B, form)]
            dv = sorted(a - b for a, b in zip(arrA, arrB))
            diff_pt = point[(A, form)]['alpha'] - point[(B, form)]['alpha']
            diffs[(form, A, B)] = (diff_pt, pct(dv, 0.025), pct(dv, 0.975))
    Jpairs = [((64, 2), (1024, 2)), ((64, 4), (1024, 4))]
    Cpairs = [((64, 2), (64, 4)), ((1024, 2), (1024, 4))]
    verdicts = {}
    for form in ('free', 'origin'):
        j_inv = all(diffs[(form, A, B)][1] <= 0 <= diffs[(form, A, B)][2] for A, B in Jpairs)
        c_inv = all(diffs[(form, A, B)][1] <= 0 <= diffs[(form, A, B)][2] for A, B in Cpairs)
        all6 = all(diffs[(form, A, B)][1] <= 0 <= diffs[(form, A, B)][2] for A, B in pairs)
        in01 = all(cis[(combo, form)][0] > 0 and cis[(combo, form)][1] < 1 for combo in combos)
        point_in01 = all(0 < point[(combo, form)]['alpha'] < 1 for combo in combos)
        verdicts[form] = dict(J_invariance_supported=j_inv, capmult_invariance_supported=c_inv,
                              all_pairwise_contain0=all6, alpha_ci_inside_0_1=in01, alpha_point_inside_0_1=point_in01)
    ok = ver
    print('T-2078 verifier: curves certified=%d rows=%d scalar_verified=%d bad_flag=%d bad_scalar=%d bad_inv=%d' % (
        NC, NROW, NROW - bad_scalar, bad_flag, bad_scalar, bad_inv))
    for combo in combos:
        print('=== (J=%d, capmult=%d) ===' % combo)
        print('  w  DB   mean_adds  mean_rnd  entries  peak  capped  useless  cap_frac  eg_rnd  eg_work')
        for w in WL:
            for db in DBL:
                cs = cellsum[(combo[0], combo[1], db, w)]
                print('%3d %3d %10.1f %9.1f %8.1f %5d %7d %8d %9.4f %7.3f %7.3f' % (
                    w, db, cs['adds'], cs['rounds'], cs['entries'], cs['peak'], cs['capped'], cs['useless'],
                    cs['cap_frac'], cs['eg_share_rnd'], cs['eg_share_work']))
        for form in ('free', 'origin'):
            f = point[(combo, form)]
            ci = cis[(combo, form)]
            print('  %-6s b(w)=%s alpha=%.4f gamma=%.4f CI [%.4f, %.4f] rms=%.1f [%.1f, %.1f] maxabs=%.1f [%.1f, %.1f]' % (
                form, ' '.join('%.4g' % b for b in f['bs']), f['alpha'], f['gamma'], ci[0], ci[1],
                f['rms'], resc[(combo, form)]['rms'][0], resc[(combo, form)]['rms'][1],
                f['maxres'], resc[(combo, form)]['maxabs'][0], resc[(combo, form)]['maxabs'][1]))
    for form in ('free', 'origin'):
        print('pairwise alpha differences (%s):' % form)
        for A, B in pairs:
            dp, lo, hi = diffs[(form, A, B)]
            print('  %s - %s: %+.4f CI [%+.4f, %+.4f] contains0=%s' % (A, B, dp, lo, hi, lo <= 0 <= hi))
        print('  verdicts:', verdicts[form])
    for key in sorted(cell_ci.keys()):
        cs = cellsum[key]; ci = cell_ci[key]
        print('CELLCI %s %s' % (key, json.dumps({
            'adds': [round(cs['adds'], 1), round(ci['adds'][0], 1), round(ci['adds'][1], 1)],
            'rounds': [round(cs['rounds'], 1), round(ci['rounds'][0], 1), round(ci['rounds'][1], 1)],
            'entries': [round(cs['entries'], 1), round(ci['entries'][0], 1), round(ci['entries'][1], 1)],
            'peak': [cs['peak'], round(ci['peak'][0], 1), round(ci['peak'][1], 1)],
            'capped': [cs['capped'], round(ci['capped'][0], 1), round(ci['capped'][1], 1)],
            'useless': [cs['useless'], round(ci['useless'][0], 1), round(ci['useless'][1], 1)],
            'capfrac': [round(cs['cap_frac'], 6), round(ci['capfrac'][0], 6), round(ci['capfrac'][1], 6)],
            'egrnd': [round(cs['eg_share_rnd'], 4), round(ci['egrnd'][0], 4), round(ci['egrnd'][1], 4)],
            'egwork': [round(cs['eg_share_work'], 4), round(ci['egwork'][0], 4), round(ci['egwork'][1], 4)],
        })))
    print('verifier_seconds=%.2f' % (time.time() - t0))

    def r4(x): return round(x, 4)
    def r4l(v): return [round(v[0], 4), round(v[1], 4)]
    final = {
        'task': 'T-2078', 'ok': ok, 'curves_certified': NC, 'rows': NROW, 'scalar_verified': NROW - bad_scalar,
        'bad_flag': bad_flag, 'bad_scalar': bad_scalar, 'bad_inv': bad_inv,
        'fits': {}, 'pairwise': {}, 'verdicts': verdicts, 'verifier_seconds': round(time.time() - t0, 2),
    }
    for combo in combos:
        key = 'J%d_cap%d' % combo
        d = {}
        for form in ('free', 'origin'):
            f = point[(combo, form)]
            d[form] = {'alpha': r4(f['alpha']), 'alpha_ci': r4l(cis[(combo, form)]), 'gamma': r4(f['gamma']),
                       'b_w': [r4(val) for val in f['bs']],
                       'rms_resid': r4(f['rms']), 'rms_resid_ci': r4l(resc[(combo, form)]['rms']),
                       'maxabs_resid': r4(f['maxres']), 'maxabs_resid_ci': r4l(resc[(combo, form)]['maxabs']),
                       'mean_resid': r4(f['meanres']),
                       'maxres_over_T0': r4(f['maxres'] / T0s[0])}
        final['fits'][key] = d
    for form in ('free', 'origin'):
        arr = []
        for A, B in pairs:
            dp, lo, hi = diffs[(form, A, B)]
            arr.append({'pair': '%s-%s' % (A, B), 'diff': r4(dp), 'ci': r4l((lo, hi)), 'contains0': bool(lo <= 0 <= hi)})
        final['pairwise'][form] = arr
    line = json.dumps(final, separators=(',', ':'))
    if len(line) > 6000:
        final.pop('pairwise', None)
        line = json.dumps(final, separators=(',', ':'))
    print(line)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
