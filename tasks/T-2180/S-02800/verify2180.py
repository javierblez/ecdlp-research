#!/usr/bin/env python3
"""T-2180: does the end-game coefficient depend on the escape arm only through escape rate?
Fresh stdlib analysis of the verified T-2181/S-02796 rows (18,000 sessions, 10 curves)."""
import base64, json, lzma, math, os, random, struct, sys, time
B = 4000
SEED = 21802026
HERE = os.path.dirname(os.path.abspath(__file__))
CELLS = [(J, m, arm) for J in (64, 256, 1024) for m in (1, 4, 16) for arm in ('rand', 'det')]

def pct(v, q):
    v = sorted(v); n = len(v); x = (n - 1) * q
    lo = int(math.floor(x)); hi = int(math.ceil(x))
    return v[lo] if lo == hi else v[lo] + (v[hi] - v[lo]) * (x - lo)

def ols(X, y):
    # X rows include intercept; normal equations with Gaussian elimination
    p = len(X[0]); n = len(y)
    A = [[sum(X[i][a] * X[i][b] for i in range(n)) for b in range(p)] for a in range(p)]
    b = [sum(X[i][a] * y[i] for i in range(n)) for a in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]; b[col], b[piv] = b[piv], b[col]
        for r in range(col + 1, p):
            f = A[r][col] / A[col][col]
            for c in range(col, p): A[r][c] -= f * A[col][c]
            b[r] -= f * b[col]
    coef = [0.0] * p
    for r in range(p - 1, -1, -1):
        coef[r] = (b[r] - sum(A[r][c] * coef[c] for c in range(r + 1, p))) / A[r][r]
    pred = [sum(X[i][j] * coef[j] for j in range(p)) for i in range(n)]
    res = [y[i] - pred[i] for i in range(n)]
    sse = sum(e * e for e in res); sst = sum((v - sum(y) / n) ** 2 for v in y)
    return coef, res, (1 - sse / sst if sst else 0.0), math.sqrt(sse / n), max(abs(e) for e in res)

def main():
    t0 = time.time()
    raw = open(os.path.join(HERE, 'rows2180.lzma.b85'), 'r', encoding='ascii').read()
    header, rest = raw.split('\n', 1)
    assert header.startswith('#META ')
    M = json.loads(header[6:])
    buf = lzma.decompress(base64.b85decode(''.join(rest.split())))
    assert len(buf) == 18000 * 13 and len(M['cells']) == 18
    cells = [tuple(c) for c in M['cells']]
    # per cell per curve sums
    sums = {c: {i: dict(n=0, ss=0, es=0, ad=0, dp=0) for i in range(10)} for c in cells}
    pos = 0
    for c in cells:
        for curve in range(10):
            for sess in range(100):
                cv, ss, es, ad, dp = struct.unpack_from('<BHIIH', buf, pos); pos += 13
                assert cv == curve and dp > 0
                d = sums[c][curve]; d['n'] += 1; d['ss'] += ss; d['es'] += es; d['ad'] += ad; d['dp'] += dp
    assert pos == len(buf)
    # bootstrap picks over curves
    rng = random.Random(SEED)
    picks = [[rng.randrange(10) for _ in range(10)] for _ in range(B)]
    # cell per-curve kappa, escape rate, spacing
    kc = {}; rc = {}; spc = {}
    for c in cells:
        kc[c] = {}; rc[c] = {}; spc[c] = {}
        for i in range(10):
            d = sums[c][i]
            kc[c][i] = d['ss'] / d['n'] / 2048.0
            rc[c][i] = d['es'] / d['ad']
            spc[c][i] = d['ad'] / d['dp']
    cell = {}
    for c in cells:
        tot = {k: sum(sums[c][i][k] for i in range(10)) for k in ('n', 'ss', 'es', 'ad', 'dp')}
        kmean = tot['ss'] / tot['n'] / 2048.0
        rmean = tot['es'] / tot['ad']
        spacing = tot['ad'] / tot['dp']
        kb = sorted(sum(kc[c][i] for i in p) / 10.0 for p in picks)
        # ratio-of-sums escape rate bootstrap
        rb = sorted(sum(sums[c][i]['es'] for i in p) / sum(sums[c][i]['ad'] for i in p) for p in picks)
        sb = sorted(sum(sums[c][i]['ad'] for i in p) / sum(sums[c][i]['dp'] for i in p) for p in picks)
        cell[c] = dict(n=tot['n'], kappa=round(kmean, 6), kappa_ci=[round(pct(kb, .025), 6), round(pct(kb, .975), 6)],
                       escape_rate=round(rmean, 8), escape_ci=[round(pct(rb, .025), 8), round(pct(rb, .975), 8)],
                       spacing=round(spacing, 2), spacing_ci=[round(pct(sb, .025), 2), round(pct(sb, .975), 2)],
                       spacing_flag=abs(spacing / 1024.0 - 1) > 0.10,
                       adds=tot['ad'], escapes=tot['es'], dps=tot['dp'])
    # matched-rate pairs: same J,m, arms different, |log(r_det/r_rand)| <= log(1.05)
    pairs = []
    for J in (64, 256, 1024):
        for m in (1, 4, 16):
            cr = cell[(J, m, 'rand')]; cd = cell[(J, m, 'det')]
            ratio = cd['escape_rate'] / cr['escape_rate']
            matched = abs(math.log(ratio)) <= math.log(1.05)
            # paired curve-bootstrap delta kappa
            db = sorted(sum(kc[(J, m, 'det')][i] - kc[(J, m, 'rand')][i] for i in p) / 10.0 for p in picks)
            dk = cd['kappa'] - cr['kappa']
            dci = [pct(db, .025), pct(db, .975)]
            pairs.append(dict(J=J, m=m, escape_ratio=round(ratio, 6), matched_5pct=matched,
                              delta_kappa=round(dk, 6), delta_ci=[round(dci[0], 6), round(dci[1], 6)],
                              delta_ci_excludes_zero=(dci[0] > 0 or dci[1] < 0)))
    # OLS models on 18 cell means
    y = [cell[c]['kappa'] for c in cells]
    rv = [cell[c]['escape_rate'] for c in cells]
    av = [1.0 if c[2] == 'det' else 0.0 for c in cells]
    lrv = [math.log10(x) for x in rv]
    models = {}
    def fit(name, cols):
        X = [[1.0 if j == 0 else cols[j - 1][i] for j in range(len(cols) + 1)] for i in range(18)]
        coef, res, r2, rmse, mx = ols(X, y)
        models[name] = dict(coef=[round(x, 6) for x in coef], r2=round(r2, 5), rmse=round(rmse, 6),
                            max_abs_resid=round(mx, 6), residuals=[round(e, 5) for e in res])
    fit('const_0.5_only', [])  # intercept only, report residual vs 0.5 separately below
    y0 = [0.5] * 18; e0 = [y[i] - 0.5 for i in range(18)]
    models['const_0.5_only'] = dict(r2=0.0, rmse=round(math.sqrt(sum(e * e for e in e0) / 18), 6),
                                    max_abs_resid=round(max(abs(e) for e in e0), 6),
                                    residuals=[round((y[i] - 0.5), 5) for i in range(18)])
    fit('escape_rate_only', [rv])
    fit('log_escape_rate_only', [lrv])
    fit('arm_only', [av])
    fit('arm_plus_escape_rate', [av, rv])
    fit('arm_plus_log_escape_rate', [av, lrv])
    # arm-specific intercept+slope (4 params) via separate arm fits
    Xr = [[1.0, rv[i]] for i in range(18) if av[i] == 0]; yr = [y[i] for i in range(18) if av[i] == 0]
    Xd = [[1.0, rv[i]] for i in range(18) if av[i] == 1]; yd = [y[i] for i in range(18) if av[i] == 1]
    cr, resr, r2r, rmser, mxr = ols(Xr, yr); cd, resd, r2d, rmsed, mxd = ols(Xd, yd)
    resall = []
    # store residuals in cells order
    ri = 0; di = 0; pres = []
    for i in range(18):
        if av[i] == 0: pres.append(resr[ri]); ri += 1
        else: pres.append(resd[di]); di += 1
    sse = sum(e * e for e in pres); sst = sum((v - sum(y) / 18) ** 2 for v in y)
    models['arm_specific_slopes'] = dict(coef=[round(x, 6) for x in (cr + cd)], r2=round(1 - sse / sst, 5),
                                         rmse=round(math.sqrt(sse / 18), 6), max_abs_resid=round(max(abs(e) for e in pres), 6),
                                         residuals=[round(e, 5) for e in pres])
    # cluster bootstrap CI for arm coefficient in arm_plus_escape_rate and arm_only
    boot_arm_plus = []; boot_arm_only = []; boot_arm_after_log = []
    for p in picks:
        yb = []; rb = []; lb = []
        for c in cells:
            if c[2] == 'det':
                kb = sum(kc[c][i] for i in p) / 10.0
                sb = sum(sums[c][i]['es'] for i in p) / sum(sums[c][i]['ad'] for i in p)
            else:
                kb = sum(kc[c][i] for i in p) / 10.0
                sb = sum(sums[c][i]['es'] for i in p) / sum(sums[c][i]['ad'] for i in p)
            yb.append(kb); rb.append(sb); lb.append(math.log10(sb))
        Xb = [[1.0, av[i], rb[i]] for i in range(18)]
        cb, _, _, _, _ = ols(Xb, yb); boot_arm_plus.append(cb[1])
        Xb2 = [[1.0, av[i]] for i in range(18)]
        cb2, _, _, _, _ = ols(Xb2, yb); boot_arm_only.append(cb2[1])
        Xb3 = [[1.0, av[i], lb[i]] for i in range(18)]
        cb3, _, _, _, _ = ols(Xb3, yb); boot_arm_after_log.append(cb3[1])
    arm_ci = [round(pct(boot_arm_plus, .025), 6), round(pct(boot_arm_plus, .975), 6)]
    arm_only_ci = [round(pct(boot_arm_only, .025), 6), round(pct(boot_arm_only, .975), 6)]
    arm_log_ci = [round(pct(boot_arm_after_log, .025), 6), round(pct(boot_arm_after_log, .975), 6)]
    # matched pairs verdict
    matched_pairs = [p for p in pairs if p['matched_5pct']]
    any_matched_sig = any(p['delta_ci_excludes_zero'] for p in matched_pairs)
    arm_after_rate_sig = not (arm_ci[0] <= 0 <= arm_ci[1])
    if any_matched_sig or arm_after_rate_sig:
        verdict = 'refutes'
    elif len(matched_pairs) > 0:
        verdict = 'supports'
    else:
        verdict = 'inconclusive'
    # S-02372 published escape-rate cross-check (36-bit cells, data decoded as data)
    cc = M.get('s02372_crosscheck_escape_rates', {})
    cc_matched = 0; cc_pairs = []
    for J in (64, 256, 1024):
        for m in (1, 4, 16):
            ra = cc['%d_%d_rand' % (J, m)]['rate']; rb = cc['%d_%d_det' % (J, m)]['rate']
            ratio = rb / ra; matched = abs(math.log(ratio)) <= math.log(1.05)
            cc_matched += int(matched)
            cc_pairs.append(dict(J=J, m=m, ratio=round(ratio, 5), matched_5pct=matched))
    final = dict(task='T-2180', verdict=verdict, matched_pairs=len(matched_pairs),
                 matched_pairs_kappa_ci_excl0=sum(p['delta_ci_excludes_zero'] for p in matched_pairs),
                 arm_effect_after_rate=[round(models['arm_plus_escape_rate']['coef'][1], 6)] + arm_ci,
                 arm_effect_after_log_rate=[round(models['arm_plus_log_escape_rate']['coef'][1], 6)] + arm_log_ci,
                 arm_only_coef=[round(models['arm_only']['coef'][1], 6)] + arm_only_ci,
                 r2_escape_only=models['escape_rate_only']['r2'], r2_arm_only=models['arm_only']['r2'],
                 r2_arm_plus_rate=models['arm_plus_escape_rate']['r2'],
                 rmse_escape_only=models['escape_rate_only']['rmse'],
                 rmse_arm_plus_rate=models['arm_plus_escape_rate']['rmse'],
                 spacing_flagged=sum(cell[c]['spacing_flag'] for c in cells),
                 s02372_crosscheck_matched_pairs=cc_matched, curves=M['n_curves'], records=M['total_records'])
    full = dict(final=final, cells={'%d_%d_%s' % c: cell[c] for c in cells}, pairs=pairs, models=models,
                s02372_crosscheck_pairs=cc_pairs)
    out = dict(summary=final, cells=full['cells'], pairs=pairs, models=models)
    sys.stdout.write(json.dumps(out, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(final, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000
    sys.stdout.write(last + '\n')

if __name__ == '__main__':
    main()
