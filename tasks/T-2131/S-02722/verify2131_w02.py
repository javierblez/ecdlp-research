#!/usr/bin/env python3
"""T-2131 verifier (w02-7395): stdlib only. Reads rows2131_w02.zlib.b64; certifies 10 44-bit curves and
160 targets; verifies every row [k]P=Q; recomputes per-cell costs, ratio residual log(measured/compound)
slopes on log x at m in {1,4,16} with curve-cluster bootstrap CIs, per-curve sign fractions, slope
differences vs m=16, absolute residual slopes and cap restarts; explicit verdict. Last line JSON <6 KB."""
import json, zlib, base64, math, random, os, sys, time
R = 4000; SEED = 21312026
CELLS = [(m, db, em) for m in (1, 4, 16) for db in (14, 16, 18) for em in (2, 1)]
C0 = math.sqrt(math.pi/4.0); W = 64; J = 256; A = 2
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
def ols(xs, ys):
    mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
    return sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs)
def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
    D = json.loads(zlib.decompress(base64.b64decode(open(os.path.join(here, 'rows2131_w02.zlib.b64'), 'rb').read())).decode())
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
        tmap[(ci, ti)] = (n, tuple(Q))
    rerr = 0; scal = 0; seen = set(); capped_total = 0
    for row in rows:
        idx, m, db, em, ci, k, adds, esc, cap, dps, ok = row
        if (idx, m, db, em) in seen or not (0 <= idx < 160) or ci != idx // 16 or ok != 1: rerr += 1
        seen.add((idx, m, db, em))
        n, Q = tmap[(ci, idx % 16)]
        if k != n or emul(k, tuple(C[ci]['P']), C[ci]['p']) != Q: rerr += 1
        else: scal += 1
        capped_total += cap
    V = {cell: [0.0]*10 for cell in CELLS}
    cell_adds = {cell: 0 for cell in CELLS}; cell_esc = {cell: 0 for cell in CELLS}; cell_cap = {cell: 0 for cell in CELLS}
    for row in rows:
        idx, m, db, em, ci, k, adds, esc, cap, dps, ok = row
        V[(m, db, em)][ci] += adds / 16.0 / math.sqrt(C[ci]['r'])
        cell_adds[(m, db, em)] += adds; cell_esc[(m, db, em)] += esc; cell_cap[(m, db, em)] += cap
    mc = {k: sum(v)/10.0 for k, v in V.items()}
    im = sum(1.0/math.sqrt(cv['r']) for cv in C)/10.0
    def xval(db): return (2.0**db)/(A*J)
    def eg(db): return W*(2.0**db)*im
    def pred(m, db, em):
        x = xval(db); f = math.sqrt(1+x) if em == 1 else 1.0
        return C0*math.sqrt(m)*f + eg(db)
    rng = random.Random(SEED); B = R
    idxb = [[rng.randrange(10) for _ in range(10)] for _ in range(B)]
    boot = {k: [sum(v[i] for i in ix)/10.0 for ix in idxb] for k, v in V.items()}
    xs = [math.log(xval(db)) for db in (14, 16, 18)]
    def ratio_res(m, t=None):
        ys = []
        for db in (14, 16, 18):
            if t is None: meas = mc[(m, db, 1)]/mc[(m, db, 2)]
            else: meas = boot[(m, db, 1)][t]/boot[(m, db, 2)][t]
            comp = pred(m, db, 1)/pred(m, db, 2)
            ys.append(math.log(meas/comp))
        return ys
    ratio = {}
    for m in (1, 4, 16):
        ys = ratio_res(m); sl = ols(xs, ys)
        bb = sorted(ols(xs, ratio_res(m, t)) for t in range(B))
        ci = [pct(bb, 0.025), pct(bb, 0.975)]
        pcs = []
        for ci_ in range(10):
            yy = []
            for db in (14, 16, 18):
                meas = V[(m, db, 1)][ci_]/V[(m, db, 2)][ci_]
                comp = pred(m, db, 1)/pred(m, db, 2)
                yy.append(math.log(meas/comp))
            pcs.append(ols(xs, yy))
        pos = sum(1 for y in pcs if y > 0)
        med = (sorted(pcs)[4] + sorted(pcs)[5])/2
        # per-curve residual medians/fractions at each x
        medx = []; fracx = []
        for j, db in enumerate((14, 16, 18)):
            vals = []
            for ci_ in range(10):
                meas = V[(m, db, 1)][ci_]/V[(m, db, 2)][ci_]
                vals.append(math.log(meas/(pred(m, db, 1)/pred(m, db, 2))))
            vals.sort(); medx.append((vals[4]+vals[5])/2); fracx.append(sum(1 for v in vals if v > 0)/10.0)
        ratio['m%d' % m] = dict(residuals=[round(y, 5) for y in ys], slope=round(sl, 5), ci=[round(ci[0], 5), round(ci[1], 5)], per_curve_positive=pos, per_curve_median=round(med, 5), per_curve_med_by_x=[round(x, 5) for x in medx], frac_pos_by_x=[round(x, 3) for x in fracx])
    # slope differences vs m=16
    diffs = {}
    for m in (1, 4):
        sl = ratio['m%d' % m]['slope'] - ratio['m16']['slope']
        bb = sorted(ols(xs, ratio_res(m, t)) - ols(xs, ratio_res(16, t)) for t in range(B))
        diffs['m%d_m16' % m] = [round(sl, 5), round(pct(bb, 0.025), 5), round(pct(bb, 0.975), 5)]
    # absolute residual slopes
    absr = {}
    for m in (1, 4, 16):
        for em in (1, 2):
            key = 'm%d_em%d' % (m, em)
            ys = [math.log(mc[(m, db, em)]/pred(m, db, em)) for db in (14, 16, 18)]
            sl = ols(xs, ys)
            bb = sorted(ols(xs, [math.log(boot[(m, db, em)][t]/pred(m, db, em)) for db in (14, 16, 18)]) for t in range(B))
            absr[key] = dict(residuals=[round(y, 5) for y in ys], slope=round(sl, 5), ci=[round(pct(bb, 0.025), 5), round(pct(bb, 0.975), 5)])
    # verdict logic
    s1 = ratio['m1']; s4 = ratio['m4']; s16 = ratio['m16']
    pos1 = s1['ci'][0] > 0; pos4 = s4['ci'][0] > 0
    overlap = lambda a, b: not (a['ci'][1] < b['ci'][0] or b['ci'][1] < a['ci'][0])
    ov1 = overlap(s1, s16); ov4 = overlap(s4, s16)
    d1 = diffs['m1_m16']; d4 = diffs['m4_m16']
    diff_excl = lambda d: (d[1] > 0 or d[2] < 0)
    if pos1 and pos4 and ov1 and ov4 and not diff_excl(d1) and not diff_excl(d4):
        verdict = 'supports'
    elif (not pos1) or (not pos4) or diff_excl(d1) or diff_excl(d4):
        verdict = 'refutes'
    else:
        verdict = 'inconclusive'
    cells = {}
    for (m, db, em) in CELLS:
        key = 'm%d_db%d_em%d' % (m, db, em)
        cells[key] = dict(n=sum(1 for r in rows if r[1] == m and r[2] == db and r[3] == em), cost=round(mc[(m, db, em)], 4), pred=round(pred(m, db, em), 4), ratio_measured_pred=round(mc[(m, db, em)]/pred(m, db, em), 4), adds_mean=round(cell_adds[(m, db, em)]/160.0, 1), escapes=cell_esc[(m, db, em)], esc_density=round(cell_esc[(m, db, em)]/cell_adds[(m, db, em)], 5), cap=cell_cap[(m, db, em)], eg_share_pct=round(100*eg(db)/mc[(m, db, em)], 2))
    out = dict(task='T-2131', curves_certified=len(C) - len({e[0] for e in cerr}), curve_errors=cerr[:5], targets_verified=len(T) - len({(e[0], e[1]) for e in terr}), target_errors=terr[:5], rows=len(rows), solved_rows=sum(1 for r in rows if r[10] == 1), scalars_verified=scal, row_errors=rerr, capped_total=capped_total, im=im, ratio=ratio, diffs=diffs, absolute=absr, cells=cells, verdict=verdict, verify_seconds=round(time.time()-t0, 2))
    exp = dict(task='T-2131', curves_certified=out['curves_certified'], curve_errors=len(cerr), targets_verified=out['targets_verified'], target_errors=len(terr), rows=len(rows), solved_rows=out['solved_rows'], scalars_verified=scal, row_errors=rerr, capped_total=capped_total, verdict=verdict, ratio_slopes={m: [ratio['m%d' % m]['slope'], ratio['m%d' % m]['ci'][0], ratio['m%d' % m]['ci'][1]] for m in (1, 4, 16)}, slope_diffs=diffs, abs_slopes={k: [absr[k]['slope'], absr[k]['ci'][0], absr[k]['ci'][1]] for k in absr})
    sys.stdout.write(json.dumps(out, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(exp, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')
if __name__ == '__main__':
    main()
