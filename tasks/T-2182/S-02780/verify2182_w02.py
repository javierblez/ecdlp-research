#!/usr/bin/env python3
"""T-2182 verifier (w02-7395): stdlib only. Reads rows2182_w02.zlib.b64 (fresh m=8,32 rows +
verified m=16 S-02722 and m=64 S-02699 controls). Certifies 10 curves/160 targets, checks all fresh
[k]P=Q, recomputes beta_rand/beta_det/beta_ratio slopes on log x at m in {8,16,32,64}, regression on
log2 m with cluster-bootstrap slope and zero-crossing CIs, per-curve signs, and explicit verdict."""
import json, zlib, base64, math, random, os, sys, time
R = 4000; SEED = 21312026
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
    D = json.loads(zlib.decompress(base64.b64decode(open(os.path.join(here, 'rows2182_w02.zlib.b64'), 'rb').read())).decode())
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
    im1 = sum(1.0/math.sqrt(cv['r']) for cv in C)/10.0
    im64 = D['im64']
    # per-curve normalized costs V[(m,db,em)] list length ncur
    V = {}
    for (m, db, em) in [(8, d, e) for d in (14, 16, 18) for e in (2, 1)] + [(32, d, e) for d in (14, 16, 18) for e in (2, 1)]:
        V[(m, db, em)] = [0.0]*10
    for row in rows:
        idx, m, db, em, ci, k, adds, esc, cap, dps, ok = row
        V[(m, db, em)][ci] += adds / 16.0 / math.sqrt(C[ci]['r'])
    for db in (14, 16, 18):
        for em in (2, 1):
            V[(16, db, em)] = D['control_m16']['%d_%d' % (db, em)]
            V[(64, db, em)] = D['control_m64']['%d_%d' % (db, em)]
    ncur = {8: 10, 16: 10, 32: 10, 64: 20}
    ims = {8: im1, 16: im1, 32: im1, 64: im64}
    mc = {k: sum(v)/len(v) for k, v in V.items()}
    def xval(db): return (2.0**db)/(A*J)
    def eg_of(m, db): return W*(2.0**db)*ims[m]
    def pred(m, db, em):
        x = xval(db); f = math.sqrt(1+x) if em == 1 else 1.0
        return C0*math.sqrt(m)*f + eg_of(m, db)
    rng = random.Random(SEED); B = R
    idx10 = [[rng.randrange(10) for _ in range(10)] for _ in range(B)]
    idx20 = [[rng.randrange(20) for _ in range(20)] for _ in range(B)]
    def mean_resamp(m, db, em, t):
        arr = V[(m, db, em)]; ix = idx20[t] if m == 64 else idx10[t]
        return sum(arr[i] for i in ix)/float(ncur[m])
    xs = [math.log(xval(db)) for db in (14, 16, 18)]
    def slopes(m, em, t=None):
        ys = []
        for db in (14, 16, 18):
            c = mc[(m, db, em)] if t is None else mean_resamp(m, db, em, t)
            ys.append(math.log(c/pred(m, db, em)))
        return ols(xs, ys)
    ms = [8, 16, 32, 64]
    xm = [math.log2(m) for m in ms]
    beta = {}
    for m in ms:
        br = slopes(m, 1); bd = slopes(m, 2)
        brb = sorted(slopes(m, 1, t) for t in range(B)); bdb = sorted(slopes(m, 2, t) for t in range(B))
        # per-curve slopes
        pc_r = []; pc_d = []
        for ci in range(ncur[m]):
            yr = [math.log(V[(m, db, 1)][ci]/pred(m, db, 1)) for db in (14, 16, 18)]
            yd = [math.log(V[(m, db, 2)][ci]/pred(m, db, 2)) for db in (14, 16, 18)]
            pc_r.append(ols(xs, yr)); pc_d.append(ols(xs, yd))
        beta[m] = dict(beta_rand=round(br, 5), rand_ci=[round(pct(brb, .025), 5), round(pct(brb, .975), 5)], beta_det=round(bd, 5), det_ci=[round(pct(bdb, .025), 5), round(pct(bdb, .975), 5)], beta_ratio=round(br-bd, 5), ratio_ci=[round(pct(brb, .025)-pct(bdb, .975), 5), round(pct(brb, .975)-pct(bdb, .025), 5)], rand_neg_curves=sum(1 for v in pc_r if v < 0), det_neg_curves=sum(1 for v in pc_d if v < 0), n_curves=ncur[m], rand_pc_median=round((sorted(pc_r)[ncur[m]//2-1]+sorted(pc_r)[ncur[m]//2])/2, 5), det_pc_median=round((sorted(pc_d)[ncur[m]//2-1]+sorted(pc_d)[ncur[m]//2])/2, 5))
    # regression beta_rand vs log2 m
    yb = [beta[m]['beta_rand'] for m in ms]
    sl = ols(xm, yb); inter = sum(yb)/len(yb) - sl*sum(xm)/len(xm)
    m0 = 2**(-inter/sl) if sl > 0 else None
    bsl = []; bm0 = []; bint = []
    for t in range(B):
        yy = [slopes(m, 1, t) for m in ms]
        s_ = ols(xm, yy)
        if s_ > 0:
            i_ = sum(yy)/len(yy) - s_*sum(xm)/len(xm)
            bsl.append((s_, i_))
            bm0.append(2**(-i_/s_))
    slope_ci = [pct([v[0] for v in bsl], .025), pct([v[0] for v in bsl], .975)]
    m0_ci = [pct(bm0, .025), pct(bm0, .975)] if len(bm0) > B//2 else None
    slope_pos = slope_ci[0] > 0
    m0_overlap = (m0_ci is not None and not (m0_ci[1] < 8 or m0_ci[0] > 48))
    m0_outside = (m0_ci is not None and (m0_ci[1] < 4 or m0_ci[0] > 128))
    beta8 = beta[8]['beta_rand']; beta32 = beta[32]['beta_rand']
    nonmono = (beta8 > 0) or (beta32 < 0)
    if (not slope_pos) or m0_outside or nonmono:
        verdict = 'refutes'
    elif slope_pos and m0_overlap and not nonmono:
        verdict = 'supports'
    else:
        verdict = 'inconclusive'
    cells = {}
    for m in ms:
        for db in (14, 16, 18):
            for em in (2, 1):
                key = 'm%d_db%d_em%d' % (m, db, em)
                rows_cell = [r for r in rows if r[1] == m and r[2] == db and r[3] == em]
                cells[key] = dict(source=('fresh' if m in (8, 32) else ('S-02722 control' if m == 16 else 'S-02699 control')), n=ncur[m], cost=round(mc[(m, db, em)], 4), pred=round(pred(m, db, em), 4), ratio_measured_pred=round(mc[(m, db, em)]/pred(m, db, em), 4))
    out = dict(task='T-2182', curves_certified=len(C) - len({e[0] for e in cerr}), curve_errors=cerr[:5], targets_verified=len(T) - len({(e[0], e[1]) for e in terr}), target_errors=terr[:5], fresh_rows=len(rows), scalars_verified=scal, row_errors=rerr, capped_total=capped_total, beta=beta, regression=dict(slope=round(sl, 5), slope_ci=[round(slope_ci[0], 5), round(slope_ci[1], 5)], intercept=round(inter, 5), zero_crossing_m=(round(m0, 3) if m0 else None), zero_crossing_ci=([round(m0_ci[0], 3), round(m0_ci[1], 3)] if m0_ci else None), valid_slope_draws=len(bsl)), verdict=verdict, cells=cells, verify_seconds=round(time.time()-t0, 2))
    exp = dict(task='T-2182', curves_certified=out['curves_certified'], curve_errors=len(cerr), targets_verified=out['targets_verified'], target_errors=len(terr), fresh_rows=len(rows), scalars_verified=scal, row_errors=rerr, capped_total=capped_total, verdict=verdict, beta_rand={m: [beta[m]['beta_rand'], beta[m]['rand_ci'][0], beta[m]['rand_ci'][1]] for m in ms}, beta_det={m: [beta[m]['beta_det'], beta[m]['det_ci'][0], beta[m]['det_ci'][1]] for m in ms}, regression=out['regression'])
    sys.stdout.write(json.dumps(out, ensure_ascii=True, separators=(',', ':')) + '\n')
    last = 'ECDLP_RESULT_JSON: ' + json.dumps(exp, ensure_ascii=True, separators=(',', ':'))
    assert len(last) < 6000, len(last)
    sys.stdout.write(last + '\n')
if __name__ == '__main__':
    main()
