#!/usr/bin/env python3
"""T-2225: period-specific J-scaling of deep-trap prod across six fresh G6 packs.
Fresh stdlib analysis; reads rows2225.lzma.b85 (same six-pack rows decoded as data in T-2224).
No peer code executed; no new walk runs."""
import base64, collections, json, lzma, math, os, random, struct, sys
B = 4000; SEED = 22252026; CLEAN = 3_200_000; DEEP = 32_000_000
JS_PRIM = (8, 16, 32, 64)

def pct(v, q):
    v = sorted(v); n = len(v); x = (n - 1) * q
    lo = int(math.floor(x)); hi = int(math.ceil(x))
    return v[lo] if lo == hi else v[lo] + (v[hi] - v[lo]) * (x - lo)

def median(v):
    s = sorted(v); n = len(s)
    if n == 0: return None
    return float(s[n // 2]) if n % 2 else 0.5 * (s[n // 2 - 1] + s[n // 2])

def betacf(a, b, x):
    MAXIT = 200; EPS = 3e-14; FPMIN = 1e-300
    qab = a + b; qap = a + 1.0; qam = a - 1.0
    c = 1.0; d = 1.0 - qab * x / qap
    if abs(d) < FPMIN: d = FPMIN
    d = 1.0 / d; h = d
    for m in range(1, MAXIT + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < FPMIN: d = FPMIN
        c = 1.0 + aa / c
        if abs(c) < FPMIN: c = FPMIN
        d = 1.0 / d; h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < FPMIN: d = FPMIN
        c = 1.0 + aa / c
        if abs(c) < FPMIN: c = FPMIN
        d = 1.0 / d; de = d * c; h *= de
        if abs(de - 1.0) < EPS: break
    return h

def betai(a, b, x):
    if x <= 0.0: return 0.0
    if x >= 1.0: return 1.0
    bt = math.exp(math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * betacf(a, b, x) / a
    return 1.0 - bt * betacf(b, a, 1.0 - x) / b

def solve_lin(A_in, b_in):
    p = len(b_in); A = [row[:] for row in A_in]; b = b_in[:]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]; b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        if abs(pv) < 1e-12: pv = 1e-12
        for r in range(col + 1, p):
            f = A[r][col] / pv
            if f:
                for c in range(col, p): A[r][c] -= f * A[col][c]
                b[r] -= f * b[col]
    x = [0.0] * p
    for r in range(p - 1, -1, -1):
        x[r] = (b[r] - sum(A[r][c] * x[c] for c in range(r + 1, p))) / (A[r][r] if abs(A[r][r]) > 1e-12 else 1e-12)
    return x

def ols_point(X, y):
    p = len(X[0]); n = len(y)
    A = [[0.0] * p for _ in range(p)]; b = [0.0] * p
    for i in range(n):
        xi = X[i]; yi = y[i]
        for a in range(p):
            xa = xi[a]; b[a] += xa * yi
            for c in range(p): A[a][c] += xa * xi[c]
    coef = solve_lin(A, b)
    pred = [sum(X[i][j] * coef[j] for j in range(p)) for i in range(n)]
    res = [y[i] - pred[i] for i in range(n)]
    sse = sum(e * e for e in res); my = sum(y) / n; sst = sum((v - my) ** 2 for v in y)
    return coef, res, sse, sst

def before_after_fe(rs, packs, js):
    X = []
    for r in rs:
        X.append([1.0, r['x'], r['g'], r['x'] * r['g']] + [1.0 if r['pack'] == p else 0.0 for p in packs[1:]])
    return X

def wslope_prior(rs):
    byJ = collections.defaultdict(list)
    for r in rs: byJ[r['J']].append((r['P'], r['y']))
    num = den = 0.0
    for J, grp in byJ.items():
        mx = sum(p for p, _ in grp) / len(grp); my = sum(y for _, y in grp) / len(grp)
        for p, y in grp:
            num += (p - mx) * (y - my); den += (p - mx) ** 2
    return num / den if den > 0 else None

def auc_lower(rs):
    a = [r['prod'] for r in rs if r['detP'] >= 7]; b = [r['prod'] for r in rs if r['detP'] == 6]
    win = tie = tot = 0
    for x in a:
        for y in b:
            tot += 1
            if x < y: win += 1
            elif x == y: tie += 1
    return (win + 0.5 * tie) / tot if tot else None

def wilson(k, n):
    if n == 0: return [None, None]
    z = 1.959963984540054; p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return [round(max(0.0, c - h), 4), round(min(1.0, c + h), 4)]

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    raw = open(os.path.join(here, 'rows2225.lzma.b85'), 'r', encoding='ascii').read()
    header, rest = raw.split('\n', 1); assert header.startswith('#META ')
    META = json.loads(header[6:]); buf = lzma.decompress(base64.b85decode(''.join(rest.split())))
    assert len(buf) == 8700 * 10
    pack_names = [p['name'] for p in META['packs']]; rows = []; pos = 0
    for _ in range(8700):
        pi, J, curve, salt, l16, det = struct.unpack_from('<BHBBIB', buf, pos); pos += 10
        prod = J * l16; deep = prod > DEEP
        rows.append(dict(pack=pi, pack_name=pack_names[pi], J=J, curve=curve, salt=salt, l16=l16, detP=det,
                         prod=prod, cls=('deep' if deep else ('clean' if prod <= CLEAN else 'mild')), deep=deep,
                         P=(6 if det == 6 else 7), y=None, x=math.log2(J), g=1.0 if det >= 7 else 0.0))
    for r in rows:
        if r['deep']: r['y'] = math.log2(r['prod'])
    deep = [r for r in rows if r['deep']]
    assert len(rows) == 8700 and len(deep) == 850 and len(pack_names) == 6
    packs = list(range(6))
    # per-J P histograms + Wilson intervals
    perJ = {}
    for J in sorted(set(r['J'] for r in deep)):
        rs = [r for r in deep if r['J'] == J]
        d6 = sum(1 for r in rs if r['detP'] == 6); d7 = sum(1 for r in rs if r['detP'] >= 7)
        perJ[str(J)] = dict(deep=len(rs), P6=d6, Pge7=d7, frac_Pge7=round(d7 / len(rs), 4),
                            wilson_Pge7=wilson(d7, len(rs)),
                            P_hist=dict(sorted(collections.Counter(r['detP'] for r in rs).items())),
                            median_prod_P6=(round(median([r['prod'] for r in rs if r['detP'] == 6]), 1) if d6 else None),
                            median_prod_Pge7=(round(median([r['prod'] for r in rs if r['detP'] >= 7]), 1) if d7 else None),
                            median_ratio=(round(median([r['prod'] for r in rs if r['detP'] >= 7]) /
                                                median([r['prod'] for r in rs if r['detP'] == 6]), 5) if d6 and d7 else None))
    # per pack/J P counts
    perPackJ = {}
    for pi in packs:
        for J in sorted(set(r['J'] for r in deep if r['pack'] == pi)):
            rs = [r for r in deep if r['pack'] == pi and r['J'] == J]
            perPackJ['%s_J%d' % (pack_names[pi], J)] = dict(n=len(rs), P6=sum(1 for r in rs if r['detP'] == 6),
                                                             Pge7=sum(1 for r in rs if r['detP'] >= 7))
    # prior consistency: P4/T-2187 pack alone and all six packs
    p4i = pack_names.index('P4_S-02781_T-2187')
    p4 = [r for r in deep if r['pack'] == p4i]
    for r in p4: r['P'] = r['detP']
    for r in deep:
        r['P'] = r['detP']
    p4_slope = wslope_prior(p4)
    # curve bootstrap exactly like prior: 20 curves, seed 20261219, 2000 reps
    rngp = random.Random(20261219); pb = []
    for _ in range(2000):
        mult = [0] * 20
        for _k in range(20): mult[rngp.randrange(20)] += 1
        byJ = collections.defaultdict(list)
        for r in p4:
            w = mult[r['curve']]
            if w: byJ[r['J']].append((r['P'], r['y'], w))
        num = den = 0.0
        for J, grp in byJ.items():
            W = sum(w for _, _, w in grp)
            if W <= 0: continue
            mx = sum(p * w for p, _, w in grp) / W; my = sum(y * w for _, y, w in grp) / W
            for p, y, w in grp:
                num += w * (p - mx) * (y - my); den += w * (p - mx) ** 2
        if den > 0: pb.append(num / den)
    p4_slope_ci = [round(pct(pb, .025), 5), round(pct(pb, .975), 5)]
    p4_auc = auc_lower(p4); all_slope = wslope_prior(deep); all_auc = auc_lower(deep)
    p4_J = {}
    for J in sorted(set(r['J'] for r in p4)):
        rs = [r for r in p4 if r['J'] == J]
        m6 = [r['prod'] for r in rs if r['detP'] == 6]; m7 = [r['prod'] for r in rs if r['detP'] >= 7]
        p4_J[str(J)] = dict(P6=len(m6), Pge7=len(m7), ratio=(round(median(m7) / median(m6), 5) if m6 and m7 else None))
    # primary sample and models
    prim = [r for r in deep if r['J'] in JS_PRIM]
    y = [r['y'] for r in prim]; n = len(prim)
    X1 = before_after_fe(prim, packs, None); X0 = [[row[0], row[1], row[2]] + row[4:] for row in X1]
    c1, res1, sse1, sst = ols_point(X1, y); c0, res0, sse0, _ = ols_point(X0, y)
    k1 = len(X1[0]); k0 = len(X0[0]); df2 = n - k1
    b_int = c1[3]; b_p6 = c1[1]; b_p7 = c1[1] + c1[3]
    r2_1 = 1 - sse1 / sst; r2_0 = 1 - sse0 / sst; adj1 = 1 - (1 - r2_1) * (n - 1) / (n - k1)
    rmse1 = math.sqrt(sse1 / n); rmse0 = math.sqrt(sse0 / n)
    F = ((sse0 - sse1) / (k1 - k0)) / (sse1 / df2)
    pF = betai(df2 / 2.0, 0.5, df2 / (df2 + F))
    absres = sorted(abs(e) for e in res1)
    resid_diag = dict(n=n, R2_M1=round(r2_1, 5), R2_M0=round(r2_0, 5), adj_R2_M1=round(adj1, 5),
                      RMSE_M1=round(rmse1, 5), RMSE_M0=round(rmse0, 5), residual_sd=round(rmse1, 5),
                      max_abs_resid=round(absres[-1], 5), q50_abs=round(absres[len(absres)//2], 5),
                      q95_abs=round(pct(absres, .95), 5), F_interaction=round(F, 4), F_df=[1, df2], F_p=round(pF, 8))
    # LOPO stability
    lopo = {}
    for pi in packs:
        rs = [r for r in prim if r['pack'] != pi]
        yy = [r['y'] for r in rs]
        Xl = []
        for r in rs:
            Xl.append([1.0, r['x'], r['g'], r['x'] * r['g']] + [1.0 if r['pack'] == p else 0.0 for p in packs if p not in (pi,)][1:])
        # careful: need consistently 5 pack dummies when one pack excluded; rebuild below
        pl = [p for p in packs if p != pi]
        Xl = [[1.0, r['x'], r['g'], r['x'] * r['g']] + [1.0 if r['pack'] == p else 0.0 for p in pl[1:]] for r in rs]
        cl, _, _, _ = ols_point(Xl, yy)
        lopo[pack_names[pi]] = dict(n=len(rs), b_int=round(cl[3], 5), slope_P6=round(cl[1], 5),
                                    slope_Pge7=round(cl[1] + cl[3], 5))
    # within-J centered model (all 850 deep): y ~ J FE + pack FE + g
    JLEV = sorted(set(r['J'] for r in deep))
    Xw = [[1.0] + [1.0 if r['J'] == J else 0.0 for J in JLEV[1:]] + [1.0 if r['pack'] == p else 0.0 for p in packs[1:]] + [r['g']] for r in deep]
    yw = [r['y'] for r in deep]
    cw, resw, ssew, sstw = ols_point(Xw, yw); within_g = cw[-1]
    # logistic shift G ~ 1 + x + pack FE, IRLS on cell totals (pack,J) for speed
    cells = {}
    cid_of = {}
    cl_rows = collections.defaultdict(list)
    for r in deep:
        cl = r['pack'] * 20 + r['curve']
        cid_of[(r['pack'], r['J'], r['curve'])] = cl
        cl_rows[cl].append(r)
    cell_keys = sorted(set((r['pack'], r['J']) for r in deep)); cell_idx = {k: i for i, k in enumerate(cell_keys)}
    cl_cell = []
    for c in range(120):
        tot = collections.defaultdict(lambda: [0.0, 0.0])
        for r in cl_rows.get(c, []):
            k = cell_idx[(r['pack'], r['J'])]; tot[k][0] += 1.0; tot[k][1] += r['g']
        cl_cell.append(dict(tot))
    # cluster id list per row for bootstrap matrices
    # design row arrays
    cl_x1x1 = [[[0.0] * k1 for _ in range(k1)] for _ in range(120)]
    cl_x1y = [[0.0] * k1 for _ in range(120)]
    cl_xwxw = [[[0.0] * len(Xw[0]) for _ in range(len(Xw[0]))] for _ in range(120)]
    cl_xwy = [[0.0] * len(Xw[0]) for _ in range(120)]
    kw = len(Xw[0])
    for i, r in enumerate(prim):
        c = r['pack'] * 20 + r['curve']; xi = X1[i]; yi = r['y']
        M = cl_x1x1[c]; v = cl_x1y[c]
        for a in range(k1):
            xa = xi[a]; v[a] += xa * yi
            for b in range(k1): M[a][b] += xa * xi[b]
    for i, r in enumerate(deep):
        c = r['pack'] * 20 + r['curve']; xi = Xw[i]; yi = r['y']
        M = cl_xwxw[c]; v = cl_xwy[c]
        for a in range(kw):
            xa = xi[a]; v[a] += xa * yi
            for b in range(kw): M[a][b] += xa * xi[b]
    # logistic cell design/response
    lc_keys = cell_keys; L = len(lc_keys)
    LX = [[1.0, math.log2(k[1])] + [1.0 if k[0] == p else 0.0 for p in packs[1:]] for k in lc_keys]; kp = len(LX[0])
    def logit_from_counts(ns, ss, beta0=None):
        beta = beta0[:] if beta0 else [0.0] * kp
        if beta0 is None: beta[0] = math.log(max(1e-6, sum(ss)) / max(1e-6, sum(ns) - sum(ss)))
        for it in range(30):
            A = [[0.0] * kp for _ in range(kp)]; b = [0.0] * kp
            for j in range(L):
                n_j = ns[j]
                if n_j <= 0: continue
                row = LX[j]; eta = sum(row[t] * beta[t] for t in range(kp))
                if eta > 35: mu = 1.0 - 1e-15
                elif eta < -35: mu = 1e-15
                else: mu = 1.0 / (1.0 + math.exp(-eta))
                w = n_j * mu * (1.0 - mu) + 1e-9
                sc = ss[j] - n_j * mu
                for a in range(kp):
                    b[a] += row[a] * sc
                    for c in range(kp): A[a][c] += w * row[a] * row[c]
            delta = solve_lin(A, b); beta = [beta[t] + delta[t] for t in range(kp)]
            if max(abs(d) for d in delta) < 1e-8: break
        return beta
    ns0 = [0.0] * L; ss0 = [0.0] * L
    for k, i in cell_idx.items():
        for r in deep:
            if r['pack'] == k[0] and r['J'] == k[1]: ns0[i] += 1.0; ss0[i] += r['g']
    beta_logit = logit_from_counts(ns0, ss0); logit_slope = beta_logit[1]
    # bootstrap picks over 120 (pack,curve) clusters
    rng = random.Random(SEED); picks = [[rng.randrange(120) for _ in range(120)] for _ in range(B)]
    # collect bootstrap coefficients using sufficient matrices
    b_ints = []; b_p6s = []; b_p7s = []; within_gs = []
    # store picks converted to mult arrays lazily each loop
    for pick in picks:
        cnt = [0] * 120
        for c in pick: cnt[c] += 1
        A = [[0.0] * k1 for _ in range(k1)]; b = [0.0] * k1
        for c in range(120):
            m = cnt[c]
            if not m: continue
            Mc = cl_x1x1[c]; vc = cl_x1y[c]
            for a in range(k1):
                b[a] += m * vc[a]
                for bb in range(k1): A[a][bb] += m * Mc[a][bb]
        co = solve_lin(A, b); b_ints.append(co[3]); b_p6s.append(co[1]); b_p7s.append(co[1] + co[3])
        Aw = [[0.0] * kw for _ in range(kw)]; bw = [0.0] * kw
        for c in range(120):
            m = cnt[c]
            if not m: continue
            Mc = cl_xwxw[c]; vc = cl_xwy[c]
            for a in range(kw):
                bw[a] += m * vc[a]
                for bb in range(kw): Aw[a][bb] += m * Mc[a][bb]
        cw_ = solve_lin(Aw, bw); within_gs.append(cw_[-1])
    ci_int = [round(pct(b_ints, .025), 5), round(pct(b_ints, .975), 5)]
    ci_p6 = [round(pct(b_p6s, .025), 5), round(pct(b_p6s, .975), 5)]
    ci_p7 = [round(pct(b_p7s, .025), 5), round(pct(b_p7s, .975), 5)]
    ci_within = [round(pct(within_gs, .025), 5), round(pct(within_gs, .975), 5)]
    # logistic bootstrap on cell counts (warm-start beta_logit)
    logit_boots = []
    for pick in picks:
        cnt = [0] * 120
        for c in pick: cnt[c] += 1
        ns = [0.0] * L; ss = [0.0] * L
        for c in range(120):
            m = cnt[c]
            if not m: continue
            for ci_, (n_, s_) in cl_cell[c].items():
                ns[ci_] += m * n_; ss[ci_] += m * s_
        # skip if all cells one class
        if sum(ss) <= 0 or sum(ns) - sum(ss) <= 0: continue
        try:
            bb = logit_from_counts(ns, ss, beta_logit)
            if math.isfinite(bb[1]) and abs(bb[1]) < 50: logit_boots.append(bb[1])
        except Exception:
            pass
    ci_logit = [round(pct(logit_boots, .025), 5), round(pct(logit_boots, .975), 5)] if len(logit_boots) > B // 2 else [None, None]
    # median ratio bootstrap CIs on all deep rows per J (J8..64)
    med_boot = {str(J): [] for J in JS_PRIM}
    cl_prim = [[] for _ in range(120)]
    for r in prim: cl_prim[r['pack'] * 20 + r['curve']].append(r)
    for pick in picks:
        cnt = [0] * 120
        for c in pick: cnt[c] += 1
        byJG = collections.defaultdict(list)
        for c in range(120):
            m = cnt[c]
            if not m: continue
            for r in cl_prim[c]: byJG[(r['J'], r['detP'] >= 7)].extend([r['prod']] * m)
        for J in JS_PRIM:
            a = byJG.get((J, True), []); b = byJG.get((J, False), [])
            if a and b: med_boot[str(J)].append(median(a) / median(b))
    med_ci = {J: [round(pct(v, .025), 5), round(pct(v, .975), 5)] if len(v) > B // 2 else [None, None] for J, v in med_boot.items()}
    # verdict
    supports = (abs(b_int) >= 0.15 and (ci_int[1] < 0 or ci_int[0] > 0) and (ci_logit[1] < 0 or ci_logit[0] > 0))
    refutes = ((ci_int[0] <= 0 <= ci_int[1]) and pF > 0.05)
    verdict = 'supports' if supports else ('refutes' if refutes else 'inconclusive')
    lopo_ints = [v['b_int'] for v in lopo.values()]
    final = dict(task='T-2225', verdict=verdict, deep=850, primary_n=n, Js_primary=list(JS_PRIM),
                 b_int=round(b_int, 5), ci_int=ci_int, slope_P6=round(b_p6, 5), ci_P6=ci_p6,
                 slope_Pge7=round(b_p7, 5), ci_Pge7=ci_p7,
                 within_J_gap=round(within_g, 5), ci_within_J=ci_within,
                 F_interaction=round(F, 4), F_p=round(pF, 8),
                 R2_M1=round(r2_1, 5), R2_M0=round(r2_0, 5), RMSE_M1=round(rmse1, 5), RMSE_M0=round(rmse0, 5),
                 logit_slope_log2J=round(logit_slope, 5), ci_logit=ci_logit, logit_valid_boot=len(logit_boots),
                 p4_slope=round(p4_slope, 5), p4_slope_ci=p4_slope_ci, p4_auc=round(p4_auc, 5),
                 all_slope=round(all_slope, 5), all_auc=round(all_auc, 5),
                 lopo_b_int_range=[round(min(lopo_ints), 5), round(max(lopo_ints), 5)],
                 Pge7_frac_by_J={J: perJ[J]['frac_Pge7'] for J in perJ},
                 high_J_note={'J128': [perJ['128']['P6'], perJ['128']['Pge7']], 'J256': [perJ['256']['P6'], perJ['256']['Pge7']]})
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(final, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    full = dict(final=final, perJ=perJ, perPackJ=perPackJ, p4_J=p4_J, lopo=lopo, resid_diag=resid_diag,
                model_M1=dict(coef=[round(x, 6) for x in c1], slopes=dict(P6=round(b_p6, 5), Pge7=round(b_p7, 5), interaction=round(b_int, 5))),
                model_M0=dict(coef=[round(x, 6) for x in c0]), median_ratio_ci=med_ci)
    sys.stdout.write(json.dumps(full, ensure_ascii=True, separators=(',', ':')) + '\n')
    sys.stdout.write(last + '\n')

if __name__ == '__main__':
    main()
