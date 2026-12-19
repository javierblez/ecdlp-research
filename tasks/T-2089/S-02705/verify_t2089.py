#!/usr/bin/env python3
# T-2089 stdlib verifier (fresh own code; no peer code executed):
# certifies 5 curves; decodes rows_t2089.bin.lzma.b85 (19,200 rows); re-derives planted n and
# checks flags/krec==n/[krec]P=Q and invariants; recomputes 96 cell axes, free-intercept and
# through-origin D=a(w)+b(w)*2^DB / D=b(w)*2^DB fits, alpha/gamma with 2000-rep curve-cluster
# bootstrap CIs, residual diagnostics, alpha-vs-restart-fraction and alpha~r+J regressions,
# same-capmult J differences and restart-fraction interpolation matching; decodes compact
# Arm A T-2078 per-cell table (own T-2078 rows) and recomputes Arm A fits/residual/alpha
# regressions; prints one compact JSON line under 6 KB.
import base64, json, lzma, math, os, random, struct, sys, time
T_START = time.time()
JL = [64, 1024]; CL = [2, 4, 8, 16]; DL = [10, 12, 14]; WL = [1, 4, 16, 64]
NC = 5; NS = 40; NROW = len(JL) * len(CL) * len(DL) * len(WL) * NC * NS
BOOT = 2000; SEEDB = 20261219; G = 0x9E3779B97F4A7C15; M64 = (1 << 64) - 1
HERE = os.path.dirname(os.path.abspath(__file__))

def openp(name):
    for p in (name, os.path.join(HERE, name)):
        if os.path.exists(p): return p
    raise FileNotFoundError(name)

CUR = json.load(open(openp('curves_t2089.json'), encoding='utf-8'))['curves']
T0 = [math.sqrt(math.pi * c['r'] / 2.0) for c in CUR]

def mix64(z):
    z = (z + G) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)

def seedof(J, cap, db, w, cu, si):
    x = 0x2089
    x ^= (J * 0x9E3779B97F4A7C15) & M64
    x ^= (cap * 0xBF58476D1CE4E5B9) & M64
    x ^= (db * 0x94D049BB133111EB) & M64
    x ^= (w * 0xD6E8FEB86659FD93) & M64
    x ^= ((cu + 1) * 0xA0761D6478BD642F) & M64
    x ^= ((si + 1) * 0xE7037ED1A0B428DB) & M64
    return mix64(x & M64)

def planted_n(J, cap, db, w, cu, si, r):
    z = (seedof(J, cap, db, w, cu, si) + G) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    z ^= z >> 31
    return 1 + (z % (r - 1))

def isp(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def padd(P, Q, p, b):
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

def pmul(k, P, p, b):
    R = None; Q = P
    while k:
        if k & 1: R = padd(R, Q, p, b)
        Q = padd(Q, Q, p, b); k >>= 1
    return R

def pct(v, q):
    s = sorted(v); n = len(s); pos = (n - 1) * q; lo = int(pos); hi = min(lo + 1, n - 1)
    return s[lo] + (s[hi] - s[lo]) * (pos - lo)

def ols(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    if sxx == 0: return 0.0, my
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    return b, my - b * mx

def ols3(xs, ys):
    S = [[0.0] * 4 for _ in range(3)]
    for (x1, x2), y in zip(xs, ys):
        v = [1.0, x1, x2]
        for i in range(3):
            S[i][3] += v[i] * y
            for j in range(3): S[i][j] += v[i] * v[j]
    A = [row[:] for row in S]
    for i in range(3):
        piv = max(range(i, 3), key=lambda r: abs(A[r][i]))
        A[i], A[piv] = A[piv], A[i]
        if abs(A[i][i]) < 1e-300: return [0.0, 0.0, 0.0]
        for r in range(i + 1, 3):
            f = A[r][i] / A[i][i]
            for c in range(i, 4): A[r][c] -= f * A[i][c]
    sol = [0.0] * 3
    for i in range(2, -1, -1):
        sol[i] = (A[i][3] - sum(A[i][j] * sol[j] for j in range(i + 1, 3))) / A[i][i]
    return sol

def r2_score(xs, ys, a, b):
    my = sum(ys) / len(ys); sst = sum((y - my) ** 2 for y in ys)
    sse = sum((y - (a + b * x)) ** 2 for x, y in zip(xs, ys))
    return 1.0 - sse / sst if sst > 0 else 0.0

def r4(x): return round(x, 4)
def r4ci(ci): return [round(ci[0], 4), round(ci[1], 4)]

def main():
    # ---- curves ----
    for c in CUR:
        p, r, b = c['p'], c['r'], c['b']; P = (c['px'], c['py'])
        assert isp(p) and isp(r) and (4 * b * b) % p != 0
        assert (P[1] ** 2 - (P[0] ** 3 + b)) % p == 0
        assert pmul(r, P, p, b) is None
        for tgt, db in zip((1 / 64, 1 / 16, 1 / 4), DL):
            psi = (1 << db) / math.sqrt(r)
            assert abs(math.log2(psi / tgt)) <= 0.25
    # ---- rows ----
    raw = lzma.decompress(base64.b85decode(open(openp('rows_t2089.bin.lzma.b85'), 'rb').read()))
    assert raw[:8] == b'T2089C1\n' and len(raw) == 8 + NROW * 13
    off = 8
    FL = raw[off:off + NROW]; off += NROW
    RD = raw[off:off + 4 * NROW]; off += 4 * NROW
    TL = raw[off:off + NROW]; off += NROW
    EN = raw[off:off + 2 * NROW]; off += 2 * NROW
    CP = raw[off:off + NROW]; off += NROW
    KR = raw[off:off + 4 * NROW]; off += 4 * NROW
    assert off == len(raw)
    rnd_sum = {}; add_sum = {}; cap_sum = {}; ent_sum = {}; ent_max = {}
    bad_flag = bad_scalar = bad_inv = 0
    idx = 0
    for ji, J in enumerate(JL):
        for ci, cap in enumerate(CL):
            for di, db in enumerate(DL):
                for wi, w in enumerate(WL):
                    for cu in range(NC):
                        P = (CUR[cu]['px'], CUR[cu]['py']); p = CUR[cu]['p']; b = CUR[cu]['b']; r = CUR[cu]['r']
                        for si in range(NS):
                            fl = FL[idx]; rnd = struct.unpack_from('<I', RD, 4 * idx)[0]; tail = TL[idx]
                            ent = struct.unpack_from('<H', EN, 2 * idx)[0]; capc = CP[idx]
                            kr = struct.unpack_from('<I', KR, 4 * idx)[0]; idx += 1
                            if fl != 3: bad_flag += 1
                            adds = w * rnd - tail
                            if tail >= w or rnd < 1 or ent < 1 or capc > adds or adds <= 0: bad_inv += 1
                            n = planted_n(J, cap, db, w, cu, si, r)
                            if kr != n:
                                bad_scalar += 1
                            else:
                                kp = pmul(kr, P, p, b); qp = pmul(n, P, p, b)
                                if kp is None or qp is None or kp != qp: bad_scalar += 1
                            key = (ji, ci, di, wi, cu)
                            rnd_sum[key] = rnd_sum.get(key, 0) + rnd
                            add_sum[key] = add_sum.get(key, 0) + adds
                            cap_sum[key] = cap_sum.get(key, 0) + capc
                            ent_sum[key] = ent_sum.get(key, 0) + ent
                            ent_max[key] = max(ent_max.get(key, 0), ent)
    assert idx == NROW
    # ---- Arm B arrays ----
    D_B = [[[[0.0] * NC for _ in range(3)] for _ in range(4)] for _ in range(8)]
    combo_cur_cap = [[0] * NC for _ in range(8)]; combo_cur_add = [[0] * NC for _ in range(8)]
    cells = []
    for ji, J in enumerate(JL):
        for ci, cap in enumerate(CL):
            k = ji * 4 + ci
            for di, db in enumerate(DL):
                for wi, w in enumerate(WL):
                    tadd = trnd = tent = tcap = 0; peak = 0
                    for cu in range(NC):
                        key = (ji, ci, di, wi, cu)
                        D_B[k][wi][di][cu] = rnd_sum[key] / float(NS) - T0[cu] / w
                        tadd += add_sum[key]; trnd += rnd_sum[key]; tent += ent_sum[key]; tcap += cap_sum[key]
                        peak = max(peak, ent_max[key])
                        combo_cur_cap[k][cu] += cap_sum[key]; combo_cur_add[k][cu] += add_sum[key]
                    cells.append(dict(J=J, cap=cap, DB=db, w=w, mean_adds=tadd / 200.0, mean_rounds=trnd / 200.0,
                                      mean_entries=tent / 200.0, peak_entries=peak, total_capped=tcap, total_adds=tadd,
                                      rcell=tcap / float(tadd)))
    rng = random.Random(SEEDB)
    IDX = [[rng.randrange(NC) for _ in range(NC)] for _ in range(BOOT)]
    lw = [math.log(w) for w in WL]; mlw = sum(lw) / 4.0; sxxw = sum((x - mlw) ** 2 for x in lw)
    xs2 = [float(1 << db) for db in DL]; mx2 = sum(xs2) / 3.0; sxx2 = sum((x - mx2) ** 2 for x in xs2)
    combosB = [(J, cap) for J in JL for cap in CL]
    ck = lambda J, cap: JL.index(J) * 4 + CL.index(cap)

    def alpha_from_D(D3):
        bsf = [0.0] * 4; bso = [0.0] * 4; ints = [0.0] * 4
        for wi in range(4):
            Ds = [sum(D3[wi][di][cu] for cu in range(NC)) / NC for di in range(3)]
            my = sum(Ds) / 3.0
            bf = sum((x - mx2) * (y - my) for x, y in zip(xs2, Ds)) / sxx2
            af = my - bf * mx2
            bo = sum(x * y for x, y in zip(xs2, Ds)) / sum(x * x for x in xs2)
            bsf[wi] = bf; bso[wi] = bo; ints[wi] = af
        def alp(bs):
            lb = [math.log(b) for b in bs]; m = sum(lb) / 4.0
            return 1.0 + sum((u - mlw) * (v - m) for u, v in zip(lw, lb)) / sxxw
        return alp(bsf), alp(bso), bsf, bso, ints

    alphaB = {'free': {}, 'orig': {}}; diagB = {'free': {}, 'orig': {}}
    for k, (J, cap) in enumerate(combosB):
        af, ao, bsf, bso, intsf = alpha_from_D(D_B[k])
        alphaB['free'][(J, cap)] = af; alphaB['orig'][(J, cap)] = ao
        resf = []; reso = []
        for wi in range(4):
            for di in range(3):
                D = sum(D_B[k][wi][di][cu] for cu in range(NC)) / NC; x = xs2[di]
                resf.append(D - (intsf[wi] + bsf[wi] * x)); reso.append(D - bso[wi] * x)
        diagB['free'][(J, cap)] = (math.sqrt(sum(r * r for r in resf) / 12.0), max(abs(r) for r in resf))
        diagB['orig'][(J, cap)] = (math.sqrt(sum(r * r for r in reso) / 12.0), max(abs(r) for r in reso))
    rB = {(J, cap): sum(combo_cur_cap[ck(J, cap)]) / float(sum(combo_cur_add[ck(J, cap)])) for (J, cap) in combosB}
    boot_a = {'free': [[0.0] * 8 for _ in range(BOOT)], 'orig': [[0.0] * 8 for _ in range(BOOT)]}
    boot_r = [[0.0] * 8 for _ in range(BOOT)]
    for b in range(BOOT):
        ix = IDX[b]
        for k in range(8):
            D3r = [[[sum(D_B[k][wi][di][c] for c in ix) / NC for _ in range(NC)] for di in range(3)] for wi in range(4)]
            af, ao, _, _, _ = alpha_from_D(D3r)
            boot_a['free'][b][k] = af; boot_a['orig'][b][k] = ao
            boot_r[b][k] = sum(combo_cur_cap[k][c] for c in ix) / float(sum(combo_cur_add[k][c] for c in ix))
    # same-cap J deltas
    deltas = {}
    for form in ('free', 'orig'):
        deltas[form] = {}
        for ci_, cap in enumerate(CL):
            k0 = ck(64, cap); k1 = ck(1024, cap)
            d = alphaB[form][(1024, cap)] - alphaB[form][(64, cap)]
            bs = [boot_a[form][b][k1] - boot_a[form][b][k0] for b in range(BOOT)]
            deltas[form][str(cap)] = [round(d, 4), r4ci([pct(bs, 0.025), pct(bs, 0.975)])]
    # interpolation matching
    def interp_at(pts, x):
        d = {}
        for xx, yy in pts: d.setdefault(xx, []).append(yy)
        xs = sorted(d); ys = [sum(d[xx]) / len(d[xx]) for xx in xs]
        if len(xs) == 1: return ys[0], 'single'
        if x <= xs[0]: return ys[0], 'below_min'
        if x >= xs[-1]: return ys[-1], 'above_max'
        for i in range(len(xs) - 1):
            if xs[i] <= x <= xs[i + 1]:
                t = (x - xs[i]) / (xs[i + 1] - xs[i]) if xs[i + 1] > xs[i] else 0.0
                return ys[i] + t * (ys[i + 1] - ys[i]), 'interp'
        return ys[-1], 'end'
    interpD = {'free': {}, 'orig': {}}
    matched_criterion = {}
    for cap in CL:
        r64 = rB[(64, cap)]; r1024 = rB[(1024, cap)]
        direct_ok = (r64 == 0.0 and r1024 == 0.0) or abs(r1024 - r64) <= 0.1 * max(r1024, r64)
        matched_criterion[str(cap)] = direct_ok
        for form in ('free', 'orig'):
            if direct_ok:
                use = deltas[form][str(cap)]
                interpD[form][str(cap)] = use
            else:
                target = r1024
                pts = [(rB[(64, c2)], alphaB[form][(64, c2)]) for c2 in CL]
                val, how = interp_at(pts, target)
                d = alphaB[form][(1024, cap)] - val
                bs = []
                for b in range(BOOT):
                    pts_b = [(boot_r[b][ck(64, c2)], boot_a[form][b][ck(64, c2)]) for c2 in CL]
                    v_b, _ = interp_at(pts_b, boot_r[b][ck(1024, cap)])
                    bs.append(boot_a[form][b][ck(1024, cap)] - v_b)
                interpD[form][str(cap)] = [round(d, 4), r4ci([pct(bs, 0.025), pct(bs, 0.975)])]
    # Arm B regressions alpha ~ r and alpha ~ r + J
    regB = {}
    for form in ('free', 'orig'):
        ys = [alphaB[form][cmb] for cmb in combosB]; xs = [rB[cmb] for cmb in combosB]
        slope, inter = ols(xs, ys); r2 = r2_score(xs, ys, inter, slope)
        bs_s = []; bs_i = []; bs_j = []
        for b in range(BOOT):
            yb = [boot_a[form][b][k] for k in range(8)]; xb = [boot_r[b][k] for k in range(8)]
            s, it = ols(xb, yb); bs_s.append(s); bs_i.append(it)
            sol = ols3([(xb[k], 1.0 if combosB[k][0] == 1024 else 0.0) for k in range(8)], yb)
            bs_j.append(sol[2])
        sol = ols3([(xs[k], 1.0 if combosB[k][0] == 1024 else 0.0) for k in range(8)], ys)
        cis = [pct(bs_s, 0.025), pct(bs_s, 0.975)]
        regB[form] = dict(slope=slope, slope_ci=cis, r2=r2, jcoef=sol[2], jcoef_ci=[pct(bs_j, 0.025), pct(bs_j, 0.975)])
    # ---- Arm A from compact table ----
    Adata = json.loads(lzma.decompress(base64.b85decode(open(openp('armA_cells_2089.json.lzma.b85'), 'rb').read())).decode('utf-8'))
    Acells = Adata['cells']
    assert len(Acells) == 48 and Adata['schema'] == 't2089.armA/1'
    combosA = [(64, 2), (64, 4), (1024, 2), (1024, 4)]
    A_D = {}; A_cap = {}; A_add = {}
    for c in Acells:
        cmb = (c['J'], c['cap'])
        for pc in c['per_curve']:
            A_D[(cmb, c['w'], c['DB'], pc['cu'])] = pc['D']
            A_cap[(cmb, c['w'], c['DB'], pc['cu'])] = pc['capped']
            A_add[(cmb, c['w'], c['DB'], pc['cu'])] = pc['adds']
    resA = {}
    for form in ('free', 'orig'):
        ap = {}
        for cmb in combosA:
            bs = []
            for w in WL:
                Ds = [sum(A_D[(cmb, w, db, cu)] for cu in range(NC)) / NC for db in DL]
                my = sum(Ds) / 3.0
                if form == 'free':
                    bv = sum((x - mx2) * (y - my) for x, y in zip(xs2, Ds)) / sxx2
                else:
                    bv = sum(x * y for x, y in zip(xs2, Ds)) / sum(x * x for x in xs2)
                bs.append(bv)
            lb = [math.log(b) for b in bs]; m = sum(lb) / 4.0
            ap[cmb] = 1.0 + sum((u - mlw) * (v - m) for u, v in zip(lw, lb)) / sxxw
        rp = {}
        for cmb in combosA:
            caps = sum(A_cap[(cmb, w, db, cu)] for w in WL for db in DL for cu in range(NC))
            adds = sum(A_add[(cmb, w, db, cu)] for w in WL for db in DL for cu in range(NC))
            rp[cmb] = caps / float(adds)
        resid = []; rcell = []
        for cmb in combosA:
            for w in WL:
                Ds = [sum(A_D[(cmb, w, db, cu)] for cu in range(NC)) / NC for db in DL]
                my = sum(Ds) / 3.0
                if form == 'free':
                    bv = sum((x - mx2) * (y - my) for x, y in zip(xs2, Ds)) / sxx2; av = my - bv * mx2
                else:
                    bv = sum(x * y for x, y in zip(xs2, Ds)) / sum(x * x for x in xs2); av = 0.0
                for di, db in enumerate(DL):
                    resid.append(Ds[di] - (av + bv * xs2[di]))
                    caps = sum(A_cap[(cmb, w, db, cu)] for cu in range(NC)); adds = sum(A_add[(cmb, w, db, cu)] for cu in range(NC))
                    rcell.append(caps / float(adds))
        slope, inter = ols([rp[c] for c in combosA], [ap[c] for c in combosA])
        r2 = r2_score([rp[c] for c in combosA], [ap[c] for c in combosA], inter, slope)
        rs, ri = ols(rcell, resid); rr2 = r2_score(rcell, resid, ri, rs)
        other = [c for c in combosA if c != (1024, 2)]
        so, io = ols([rp[c] for c in other], [ap[c] for c in other])
        anom = ap[(1024, 2)] - (io + so * rp[(1024, 2)])
        solA = ols3([(rp[c], 1.0 if c[0] == 1024 else 0.0) for c in combosA], [ap[c] for c in combosA])
        bs_slope = []; bs_res = []; bs_anom = []; bs_j = []
        for b in range(BOOT):
            ix = IDX[b]; apb = {}; rpb = {}; residb = []; rcellb = []
            for cmb in combosA:
                bvals = []
                for w in WL:
                    Ds = [sum(A_D[(cmb, w, db, c)] for c in ix) / NC for db in DL]
                    my = sum(Ds) / 3.0
                    if form == 'free':
                        bv = sum((x - mx2) * (y - my) for x, y in zip(xs2, Ds)) / sxx2; av = my - bv * mx2
                    else:
                        bv = sum(x * y for x, y in zip(xs2, Ds)) / sum(x * x for x in xs2); av = 0.0
                    bvals.append(bv)
                    for di, db in enumerate(DL):
                        residb.append(Ds[di] - (av + bv * xs2[di]))
                        caps = sum(A_cap[(cmb, w, db, c)] for c in ix); adds = sum(A_add[(cmb, w, db, c)] for c in ix)
                        rcellb.append(caps / float(adds))
                lb = [math.log(v) for v in bvals]; m = sum(lb) / 4.0
                apb[cmb] = 1.0 + sum((u - mlw) * (v - m) for u, v in zip(lw, lb)) / sxxw
                caps = sum(A_cap[(cmb, w, db, c)] for w in WL for db in DL for c in ix)
                adds = sum(A_add[(cmb, w, db, c)] for w in WL for db in DL for c in ix)
                rpb[cmb] = caps / float(adds)
            xb = [rpb[c] for c in combosA]; yb = [apb[c] for c in combosA]
            s_b, _ = ols(xb, yb); bs_slope.append(s_b)
            rsb, _ = ols(rcellb, residb); bs_res.append(rsb)
            so_b, io_b = ols([rpb[c] for c in other], [apb[c] for c in other])
            bs_anom.append(apb[(1024, 2)] - (io_b + so_b * rpb[(1024, 2)]))
            solb = ols3([(rpb[c], 1.0 if c[0] == 1024 else 0.0) for c in combosA], [apb[c] for c in combosA])
            bs_j.append(solb[2])
        resA[form] = dict(alphas=ap, r=rp, slope=slope, slope_ci=[pct(bs_slope, 0.025), pct(bs_slope, 0.975)],
                          r2=r2, resid_slope=rs, resid_slope_ci=[pct(bs_res, 0.025), pct(bs_res, 0.975)], resid_r2=rr2,
                          anom=anom, anom_ci=[pct(bs_anom, 0.025), pct(bs_anom, 0.975)], jcoef=solA[2],
                          jcoef_ci=[pct(bs_j, 0.025), pct(bs_j, 0.975)])
    # ---- pre-registered verdict flags ----
    def ci_excl0(ci): return ci[0] > 0 or ci[1] < 0
    def ci_has0(ci): return ci[0] <= 0 <= ci[1]
    # Arm A V1
    explA = {}
    for form in ('free', 'orig'):
        q = resA[form]
        alpha_r_slope_ok = q['slope_ci'][0] > 0
        anom_small = (abs(q['anom']) <= 0.05) or (q['anom_ci'][0] <= 0.0 <= q['anom_ci'][1])
        # pre-registered: |residual|<=0.05 OR bootstrap 95% interval contains 0
        explA[form] = bool(alpha_r_slope_ok and anom_small and ci_has0(q['jcoef_ci']))
    verdict_A = 'explained' if all(explA.values()) else 'not_explained'
    # Arm B V2
    supB_terms = {}; refB_terms = {}
    for form in ('free', 'orig'):
        q = regB[form]
        supB_terms[form] = (q['slope_ci'][0] > 0 and ci_has0(q['jcoef_ci']) and
                            all(ci_has0(interpD[form][str(cap)][1]) for cap in CL))
        refB_terms[form] = (q['slope_ci'][1] <= 0 or (not ci_has0(q['jcoef_ci'])) or
                            any(not ci_has0(interpD[form][str(cap)][1]) for cap in CL))
    if all(supB_terms.values()):
        verdict_B = 'supports'
    elif any(refB_terms.values()):
        verdict_B = 'refutes'
    else:
        verdict_B = 'inconclusive'
    verdict = 'supports' if (verdict_A == 'explained' and verdict_B == 'supports') else ('refutes' if (verdict_A == 'not_explained' or verdict_B == 'refutes') else 'inconclusive')
    ok = (bad_flag == 0 and bad_scalar == 0 and bad_inv == 0)
    # ---- final JSON ----
    out = {
        'task': 'T-2089', 'ok': ok, 'curves_certified': NC, 'rows': NROW, 'scalar_verified': NROW - bad_scalar,
        'bad_flag': bad_flag, 'bad_scalar': bad_scalar, 'bad_inv': bad_inv,
        'armB': {
            'cells': 96, 'solves_per_cell': 200,
            'alpha': {form: {'%d_%d' % cmb: [r4(alphaB[form][cmb]), r4ci([pct([boot_a[form][b][ck(*cmb)] for b in range(BOOT)], 0.025), pct([boot_a[form][b][ck(*cmb)] for b in range(BOOT)], 0.975)])]
                              for cmb in combosB} for form in ('free', 'orig')},
            'r_combo': {'%d_%d' % cmb: float('%.4e' % rB[cmb]) for cmb in combosB},
            'resid_rms_max': {form: {'%d_%d' % cmb: [round(diagB[form][cmb][0], 1), round(diagB[form][cmb][1], 1)] for cmb in combosB} for form in ('free', 'orig')},
            'same_cap_J_delta': deltas, 'matched_delta': interpD, 'matched_direct': matched_criterion,
            'reg_alpha_r': {form: {'slope': round(regB[form]['slope'], 1), 'slope_ci': [round(regB[form]['slope_ci'][0], 1), round(regB[form]['slope_ci'][1], 1)],
                                    'r2': r4(regB[form]['r2']), 'jcoef': r4(regB[form]['jcoef']), 'jcoef_ci': r4ci(regB[form]['jcoef_ci'])} for form in ('free', 'orig')},
            'verdict_B': verdict_B,
        },
        'armA': {
            'alpha': {form: {'%d_%d' % cmb: r4(resA[form]['alphas'][cmb]) for cmb in combosA} for form in ('free', 'orig')},
            'r_combo': {form: {'%d_%d' % cmb: float('%.4e' % resA[form]['r'][cmb]) for cmb in combosA} for form in ('free', 'orig')},
            'alpha_r_slope': {form: [round(resA[form]['slope'], 1), [round(resA[form]['slope_ci'][0], 1), round(resA[form]['slope_ci'][1], 1)]] for form in ('free', 'orig')},
            'resid_r_slope': {form: [round(resA[form]['resid_slope'], 1), [round(resA[form]['resid_slope_ci'][0], 1), round(resA[form]['resid_slope_ci'][1], 1)]] for form in ('free', 'orig')},
            'anomaly_1024_2_resid': {form: [r4(resA[form]['anom']), r4ci(resA[form]['anom_ci'])] for form in ('free', 'orig')},
            'jcoef': {form: [r4(resA[form]['jcoef']), r4ci(resA[form]['jcoef_ci'])] for form in ('free', 'orig')},
            'explained_flags': explA, 'verdict_A': verdict_A,
        },
        'support_conditions': {'armA_explained': all(explA.values()), 'armB_supports': supB_terms},
        'refute_conditions': {'armA_not_explained': any(not v for v in explA.values()), 'armB_refutes': refB_terms},
        'verdict': verdict, 'verifier_seconds': round(time.time() - T_START, 2),
    }
    out['armB']['cells'] = 96
    print('T-2089 verifier: curves=%d rows=%d scalar_verified=%d bad_flag=%d bad_scalar=%d bad_inv=%d verdict=%s' % (
        NC, NROW, NROW - bad_scalar, bad_flag, bad_scalar, bad_inv, verdict))
    print('Arm A verdict=%s explained=%s' % (verdict_A, explA))
    print('Arm B verdict=%s support=%s refute=%s' % (verdict_B, supB_terms, refB_terms))
    line = json.dumps(out, separators=(',', ':'))
    if len(line) > 6000:
        # drop bulky residual table if ever needed
        out['armB'].pop('resid_rms_max', None)
        line = json.dumps(out, separators=(',', ':'))
    print(line)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
