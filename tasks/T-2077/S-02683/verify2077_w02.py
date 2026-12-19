#!/usr/bin/env python3
"""T-2077 verifier (w02-7395): stdlib only. Reads rows2077_w02.zlib.b64; certifies 8 44-bit curves
and 160 targets; verifies every row [k]P=Q; recomputes per-cell normalized costs, absolute random-escape
residual slopes on log(x) at fixed m with curve-cluster bootstrap CIs (B=4000), paired random/det ratios
vs compounding and saturating predictions, end-game shares, cap restarts. Last line ECDLP_RESULT_JSON (<6 KB)."""
import json, zlib, base64, math, random, os, sys, time
R = 4000; SEED = 20772026
C0 = math.sqrt(math.pi / 4.0); W = 64; J = 256; A = 2
CELLS = [(m, db, em) for m in (64, 16) for db in (14, 16, 18) for em in (2, 1)]
def isp(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d & 1 == 0: d >>= 1; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n-1: continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3*x1*x1) * pow(2*y1, -1, p) % p
    else:
        m = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (m*m - x1 - x2) % p
    return (x3, (m*(x1-x3) - y1) % p)
def emul(k, P, p):
    Rr = None; A_ = P
    while k:
        if k & 1: Rr = eadd(Rr, A_, p)
        k >>= 1
        if k: A_ = eadd(A_, A_, p)
    return Rr
def pct(v, q):
    v = sorted(v); n = len(v); x = (n-1)*q; lo = int(math.floor(x)); hi = int(math.ceil(x))
    return v[lo] if lo == hi else v[lo] + (v[hi]-v[lo])*(x-lo)
def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
    D = json.loads(zlib.decompress(base64.b64decode(open(os.path.join(here, 'rows2077_w02.zlib.b64'), 'rb').read())).decode())
    C = D['curves']; T = D['targets']; rows = D['rows']
    cerr = []
    for ci, cv in enumerate(C):
        p, r, b = cv['p'], cv['r'], cv['b']; P = tuple(cv['P'])
        if not (isp(p) and isp(r)): cerr.append((ci, 'prime'))
        if p.bit_length() != 44 or r.bit_length() != 44: cerr.append((ci, 'bits'))
        if (P[1]*P[1] - (P[0]**3 + b)) % p != 0: cerr.append((ci, 'oncurve'))
        if emul(r, P, p) is not None: cerr.append((ci, 'order'))
        if r*r <= 16*p: cerr.append((ci, 'hasse'))
    terr = []; tmap = {}
    for ci, ti, n, Q in T:
        if not (1 <= n < C[ci]['r']): terr.append((ci, ti, 'range'))
        if emul(n, tuple(C[ci]['P']), C[ci]['p']) != tuple(Q): terr.append((ci, ti, 'nP'))
    tmap = {(ci, ti): (n, tuple(Q)) for ci, ti, n, Q in T}
    rerr = 0; scal = 0; seen = set(); capped_total = 0
    for row in rows:
        idx, m, db, em, ci, k, adds, capped, esc, dps, spawns, ok = row
        if (idx, m, db, em) in seen or not (0 <= idx < 160) or ci != idx // 20 or ok != 1: rerr += 1
        seen.add((idx, m, db, em))
        n, Q = tmap[(ci, idx % 20)]
        if k != n or emul(k, tuple(C[ci]['P']), C[ci]['p']) != Q: rerr += 1
        else: scal += 1
        capped_total += capped
    # per-instance normalized cost adds/sqrt(r); aggregate per cell per curve
    V = {}
    for ci, cv in enumerate(C):
        invr = 1.0 / math.sqrt(cv['r'])
        for (m, db, em) in CELLS:
            V.setdefault((m, db, em), [0.0]*8)
    for row in rows:
        idx, m, db, em, ci, k, adds = row[:7]
        V[(m, db, em)][ci] += adds / 20.0 / math.sqrt(C[ci]['r'])
    mc = {k: sum(v)/8.0 for k, v in V.items()}
    im = sum(1.0/math.sqrt(cv['r']) for cv in C) / 8.0
    def xval(db): return (2.0**db) / (A * J)
    def eg(db): return W * (2.0**db) * im
    def pred(m, db, em):
        x = xval(db); f = math.sqrt(1.0 + x) if em == 1 else 1.0
        return C0 * math.sqrt(m) * f + eg(db)
    # bootstrap curve-cluster aligned
    rng = random.Random(SEED)
    idx_b = [[rng.randrange(8) for _ in range(8)] for _ in range(R)]
    boot = {}
    for k, v in V.items():
        boot[k] = [sum(v[i] for i in ix)/8.0 for ix in idx_b]
    def slope_for(m, cells, kind='abs'):
        # cells list of (m,db,em); residual log(mc) - log(pred) (abs) or log(mc_rand/mc_det)-log(predratio)
        xs = []
        ys = []
        for (mm, db, em) in cells:
            xs.append(math.log(xval(db)))
            if kind == 'abs': ys.append(math.log(mc[(mm, db, em)]) - math.log(pred(mm, db, em)))
            else: ys.append(math.log(mc[(mm, db, 1)]/mc[(mm, db, 2)]) - math.log(pred(mm, db, 1)/pred(mm, db, 2)))
        def sl(yy):
            mx = sum(xs)/len(xs); my = sum(yy)/len(yy)
            return sum((x-mx)*(y-my) for x, y in zip(xs, yy)) / sum((x-mx)**2 for x in xs)
        s = sl(ys); bb = []
        for t in range(R):
            yy = []
            for (mm, db, em) in cells:
                if kind == 'abs':
                    mb = boot[(mm, db, em)][t]
                    yy.append(math.log(mb) - math.log(pred(mm, db, em)))
                else:
                    yy.append(math.log(boot[(mm, db, 1)][t] / boot[(mm, db, 2)][t]) - math.log(pred(mm, db, 1)/pred(mm, db, 2)))
            bb.append(sl(yy))
        return dict(slope=round(s, 6), ci=[round(pct(bb, 0.025), 6), round(pct(bb, 0.975), 6)], residuals=[round(y, 6) for y in ys], x=[round(math.exp(z), 3) for z in xs])
    slopes = {}
    slopes['m64_abs'] = slope_for(64, [(64, db, 1) for db in (14, 16, 18)], 'abs')
    slopes['m16_abs'] = slope_for(16, [(16, db, 1) for db in (14, 16, 18)], 'abs')
    # pooled fixed-m slope: center residual and log x by m (within-m estimator)
    def pool_slope(cells):
        xs = []; ys = []; ms = []
        for (mm, db, em) in cells:
            xs.append(math.log(xval(db))); ys.append(math.log(mc[(mm, db, em)]) - math.log(pred(mm, db, em))); ms.append(mm)
        def sl(xx, yy):
            num = den = 0.0
            for mm in (64, 16):
                ii = [i for i in range(len(xx)) if ms[i] == mm]
                if not ii: continue
                mx = sum(xx[i] for i in ii)/len(ii); my = sum(yy[i] for i in ii)/len(ii)
                for i in ii:
                    num += (xx[i]-mx)*(yy[i]-my); den += (xx[i]-mx)**2
            return num/den
        s = sl(xs, ys); bb = []
        for t in range(R):
            yy = [math.log(boot[(mm, db, em)][t]) - math.log(pred(mm, db, em)) for (mm, db, em) in cells]
            bb.append(sl(xs, yy))
        return dict(slope=round(s, 6), ci=[round(pct(bb, 0.025), 6), round(pct(bb, 0.975), 6)])
    slopes['pooled_fixed_m_abs'] = pool_slope([(m, db, 1) for m in (64, 16) for db in (14, 16, 18)])
    # paired ratio cells
    paired = {}
    for m in (64, 16):
        for db in (14, 16, 18):
            meas = mc[(m, db, 1)] / mc[(m, db, 2)]
            bb = sorted(boot[(m, db, 1)][t] / boot[(m, db, 2)][t] for t in range(R))
            x = xval(db)
            comp = pred(m, db, 1) / pred(m, db, 2)
            sat = (C0*max(math.sqrt(m), math.sqrt(1+x)) + eg(db)) / (C0*math.sqrt(m) + eg(db))
            paired['m%d_db%d' % (m, db)] = dict(measured=round(meas, 4), ci=[round(pct(bb, 0.025), 4), round(pct(bb, 0.975), 4)], compound=round(comp, 4), saturating=round(sat, 4), shortfall_vs_compound_pct=round(100*(meas/comp - 1.0), 2), contains_compound=bool(pct(bb, 0.025) <= comp <= pct(bb, 0.975)), contains_saturating=bool(pct(bb, 0.025) <= sat <= pct(bb, 0.975)))
    # per-cell summaries: mean cost, endgame share, cap restarts
    cells = {}
    for (m, db, em) in CELLS:
        rs = [r for r in rows if r[1] == m and r[2] == db and r[3] == em]
        cells['m%d_db%d_em%d' % (m, db, em)] = dict(n=len(rs), mean_cost_sqrt=round(mc[(m, db, em)], 4), mean_adds=round(sum(r[6] for r in rs)/len(rs), 1), sd_adds=round(math.sqrt(sum((r[6]-sum(x[6] for x in rs)/len(rs))**2 for r in rs)/(len(rs)-1)), 1) if len(rs) > 1 else 0, capped_total=sum(r[7] for r in rs), capped_runs=sum(1 for r in rs if r[7] > 0), escapes_total=sum(r[8] for r in rs), predictions=round(pred(m, db, em), 4), endgame_share_pct=round(100.0*eg(db)/mc[(m, db, em)], 2), ratio_measured_to_pred=round(mc[(m, db, em)]/pred(m, db, em), 4))
    verdict = 'saturating_intercept' if (slopes['m64_abs']['ci'][0] <= 0 <= slopes['m64_abs']['ci'][1]) else 'leading_term_defect'
    exp = dict(task='T-2077', curves_certified=len(C) - len({e[0] for e in cerr}), curve_errors=len(cerr), targets_verified=len(T) - len({(e[0], e[1]) for e in terr}), target_errors=len(terr), rows=len(rows), solved_rows=sum(1 for r in rows if r[11] == 1), scalars_verified=scal, row_errors=rerr, capped_total=capped_total,
               slope_m64=slopes['m64_abs']['slope'], slope_m64_ci=slopes['m64_abs']['ci'], slope_m16=slopes['m16_abs']['slope'], slope_m16_ci=slopes['m16_abs']['ci'], slope_pooled=slopes['pooled_fixed_m_abs']['slope'], slope_pooled_ci=slopes['pooled_fixed_m_abs']['ci'], verdict=verdict,
               paired={k: [v['measured'], v['ci'][0], v['ci'][1], v['compound'], v['saturating'], v['shortfall_vs_compound_pct']] for k, v in paired.items()})
    full = dict(task='T-2077', curves_certified=len(C) - len({e[0] for e in cerr}), curve_errors=cerr[:5], targets_verified=len(T) - len({(e[0], e[1]) for e in terr}), target_errors=terr[:5], rows=len(rows), solved_rows=exp['solved_rows'], scalars_verified=scal, row_errors=rerr, capped_total=capped_total, slopes=slopes, paired=paired, cells=cells, verdict=verdict, im=im, verify_seconds=round(time.time() - t0, 2))
    sys.stdout.write(json.dumps(full, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(exp, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')
if __name__ == '__main__':
    main()
