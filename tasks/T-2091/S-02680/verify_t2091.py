#!/usr/bin/env python3
"""T-2091 fresh stdlib-only decoder/auditor of the shipped S-02663 rows and curves.
No peer code executed.  Recomputes axes, fits, exact 5^5 and seeded-2000 paired
bootstrap CIs, residual CIs, cap-restart fractions and attribution regressions.
Last stdout line: ECDLP_RESULT_JSON: {...} (<6 KB) matching reproduce.expected."""
import base64, itertools, json, lzma, math, os, random, struct, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
NC = 5; NSOLVE = 40
JL = [64, 1024]; CL = [2, 4]; DBL = [10, 12, 14]; WL = [1, 4, 16, 64]
REC = struct.Struct("<BIIIIII")
M64 = (1 << 64) - 1; G = 0x9E3779B97F4A7C15
BSEED = 20261219; SEEDN = 2000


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
    st = (seedof(j, cap, db, w, c, s) + G) & M64
    z = ((st ^ (st >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    z = z ^ (z >> 31)
    return 1 + (z % (r - 1))


def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def ec_add(P, Q, p):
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


def ec_mul(k, P, p):
    R = None; Q = P
    while k:
        if k & 1: R = ec_add(R, Q, p)
        k >>= 1
        if k: Q = ec_add(Q, Q, p)
    return R


def pct(sv, q):
    sv = sorted(sv)
    n = len(sv); pos = (n - 1) * q; lo = int(math.floor(pos)); hi = int(math.ceil(pos))
    if lo == hi: return sv[lo]
    return sv[lo] + (sv[hi] - sv[lo]) * (pos - lo)


def ols(X, y):
    p = len(X[0]); n = len(X)
    A = [[sum(X[i][r] * X[i][c] for i in range(n)) for c in range(p)] for r in range(p)]
    b = [sum(X[i][r] * y[i] for i in range(n)) for r in range(p)]
    M = [A[i] + [b[i]] for i in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-18: return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, p + 1): M[col][j] /= pv
        for r in range(p):
            if r != col:
                f = M[r][col]
                if f:
                    for j in range(col, p + 1): M[r][j] -= f * M[col][j]
    return [M[i][p] for i in range(p)]


def fit_alpha(Dmap, form):
    bs = []; ints = []
    for w in WL:
        xs = [float(1 << db) for db in DBL]; ys = [Dmap[(w, db)] for db in DBL]
        if form == "origin":
            b = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs); a = 0.0
        else:
            mx = sum(xs) / 3; my = sum(ys) / 3
            b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs); a = my - b * mx
        bs.append(b); ints.append(a)
    lw = [math.log(w) for w in WL]; ly = [math.log(b) for b in bs]
    mx = sum(lw) / 4; my = sum(ly) / 4
    slope = sum((x - mx) * (y - my) for x, y in zip(lw, ly)) / sum((x - mx) ** 2 for x in lw)
    res = []
    for iw, w in enumerate(WL):
        for db in DBL:
            x = float(1 << db); y = Dmap[(w, db)]
            pred = bs[iw] * x if form == "origin" else ints[iw] + bs[iw] * x
            res.append(y - pred)
    ys_all = [Dmap[(w, db)] for w in WL for db in DBL]; my_all = sum(ys_all) / 12
    ss_res = sum(r * r for r in res); ss_tot = sum((y - my_all) ** 2 for y in ys_all)
    return dict(bs=bs, ints=ints, alpha=1.0 + slope, gamma=slope, maxres=max(abs(r) for r in res),
                r2=(1 - ss_res / ss_tot if ss_tot > 0 else 1.0), residuals=res)


def r4(x): return round(x, 4)
def r3(x): return round(x, 3)
def r2l(v): return [round(v[0], 4), round(v[1], 4)]
def r6(x): return round(x, 6)
def sig(x): return float("%.4g" % x)


def main():
    t0 = time.time()
    curves = json.load(open(os.path.join(HERE, "curves_t2078.json"), encoding="utf-8"))["curves"]
    assert len(curves) == NC
    for c in curves:
        p, r, b = c["p"], c["r"], c["b"]; P = (c["px"], c["py"])
        assert is_prime(p) and is_prime(r) and p == (1 << 32) - c["c"]
        assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
        assert ec_mul(r, P, p) is None
        assert abs((p + 1) - r) <= 2 * math.isqrt(p) + 2
        sq = math.sqrt(r)
        for db, tgt in ((10, 1 / 64), (12, 1 / 16), (14, 1 / 4)):
            assert abs(math.log2((1 << db) / sq) - math.log2(tgt)) <= 0.25
    T0 = [math.sqrt(math.pi * c["r"] / 2.0) for c in curves]
    raw = lzma.decompress(base64.b64decode(open(os.path.join(HERE, "rows_t2078.bin.lzma.b64"), "rb").read()))
    assert len(raw) == 9600 * 25
    bad_flag = bad_scalar = bad_inv = 0
    cells = {}; idx = 0
    for J in JL:
        for cap in CL:
            for db in DBL:
                for w in WL:
                    for cu, cur in enumerate(curves):
                        lst = []
                        for s in range(NSOLVE):
                            fl, adds, rounds, entries, useless, capped, krec = REC.unpack_from(raw, idx * 25); idx += 1
                            if fl != 3: bad_flag += 1
                            n = planted_n(J, cap, db, w, cu, s, cur["r"])
                            if krec != n: bad_scalar += 1
                            else:
                                P = (cur["px"], cur["py"]); p = cur["p"]
                                if ec_mul(krec, P, p) != ec_mul(n, P, p): bad_scalar += 1
                            if adds < rounds or adds > w * rounds or rounds < 1 or entries < 1: bad_inv += 1
                            if useless > entries + 1 or capped > adds: bad_inv += 1
                            lst.append((adds, rounds, entries, useless, capped, krec))
                        cells[(J, cap, db, w, cu)] = lst
    ok_rows = (bad_flag == 0 and bad_scalar == 0 and bad_inv == 0)

    Dcur = {}; cap_c = {}; adds_c = {}; cellsum = {}
    for J in JL:
        for cap in CL:
            for db in DBL:
                for w in WL:
                    D = []; cp = []; ad = []; rnd = []
                    for cu in range(NC):
                        lst = cells[(J, cap, db, w, cu)]
                        a = sum(x[0] for x in lst) / NSOLVE; rd = sum(x[1] for x in lst) / NSOLVE
                        D.append(rd - T0[cu] / w); cp.append(sum(x[4] for x in lst)); ad.append(sum(x[0] for x in lst)); rnd.append(rd)
                    Dcur[(J, cap, db, w)] = D; cap_c[(J, cap, db, w)] = cp; adds_c[(J, cap, db, w)] = ad
                    cellsum[(J, cap, db, w)] = dict(adds=sum(ad) / NC, rounds=sum(rnd) / NC, D=sum(D) / NC,
                                                     capped=sum(cp), cap_frac=sum(cp) / sum(ad),
                                                     cap_per_solve=sum(cp) / (NC * NSOLVE),
                                                     cap_round_share=sum(cp) / (sum(rnd) * NSOLVE))

    combos = [(J, cap) for J in JL for cap in CL]
    forms = ["free", "origin"]
    point = {}
    for combo in combos:
        J, cap = combo
        for form in forms:
            Dmap = {(w, db): sum(Dcur[(J, cap, db, w)]) / NC for w in WL for db in DBL}
            point[(combo, form)] = fit_alpha(Dmap, form)

    # cap fractions by combo
    combo_cap = {}
    for combo in combos:
        J, cap = combo
        ct = sum(sum(cap_c[(J, cap, db, w)]) for w in WL for db in DBL)
        at = sum(sum(adds_c[(J, cap, db, w)]) for w in WL for db in DBL)
        fr = [cellsum[(J, cap, db, w)]["cap_frac"] for w in WL for db in DBL]
        ps = [cellsum[(J, cap, db, w)]["cap_per_solve"] for w in WL for db in DBL]
        combo_cap[combo] = dict(capped=ct, adds=at, pooled=ct / at, mean_cell=sum(fr) / 12, mean_per_solve=sum(ps) / 12,
                                min_cell=min(fr), max_cell=max(fr))

    all_tuples = list(itertools.product(range(NC), repeat=NC))
    rng = random.Random(BSEED)
    boots_seed = [[rng.randrange(NC) for _ in range(NC)] for _ in range(SEEDN)]

    def boot_all(tuples):
        alpha_vals = {(c, f): [] for c in combos for f in forms}
        res_vals = {(c, f): [] for c in combos for f in forms}
        fbar_vals = {c: [] for c in combos}
        for tup in tuples:
            for combo in combos:
                J, cap = combo
                ct = at = 0
                for w in WL:
                    for db in DBL:
                        ct += sum(cap_c[(J, cap, db, w)][j] for j in tup)
                        at += sum(adds_c[(J, cap, db, w)][j] for j in tup)
                fbar_vals[combo].append(ct / at)
                for form in forms:
                    Dmap = {}
                    for w in WL:
                        for db in DBL:
                            Dmap[(w, db)] = sum(Dcur[(J, cap, db, w)][j] for j in tup) / NC
                    fa = fit_alpha(Dmap, form)
                    alpha_vals[(combo, form)].append(fa["alpha"])
                    res_vals[(combo, form)].append(fa["residuals"])
        return alpha_vals, res_vals, fbar_vals

    alpha_ex, res_ex, fbar_ex = boot_all(all_tuples)
    alpha_sd, res_sd, fbar_sd = boot_all(boots_seed)

    def boot_summary(alpha_vals, res_vals, fbar_vals, tuples):
        cis = {}; rcis = {}
        for combo in combos:
            for form in forms:
                arr = sorted(alpha_vals[(combo, form)])
                cis[(combo, form)] = (pct(arr, 0.025), pct(arr, 0.975))
                mx = []; r2s = []
                J, cap = combo
                for vals in res_vals[(combo, form)]:
                    # residuals shape 12; compute maxabs and R2 against Dmap? recompute r2 via total variance needs Dmap; use maxabs and rms proxy
                    mx.append(max(abs(r) for r in vals) / T0[0])
                mx.sort()
                rcis[(combo, form)] = (pct(mx, 0.025), pct(mx, 0.975))
        pairs = [(combos[i], combos[j]) for i in range(4) for j in range(i + 1, 4)]
        pw = {}
        for form in forms:
            for A, B in pairs:
                aA = alpha_vals[(A, form)]; aB = alpha_vals[(B, form)]
                dv = sorted(x - y for x, y in zip(aA, aB))  # REPLICATE-PAIRED (arrays never sorted before subtraction)
                pt = point[(A, form)]["alpha"] - point[(B, form)]["alpha"]
                lo = pct(dv, 0.025); hi = pct(dv, 0.975)
                pw[(form, A, B)] = (pt, lo, hi, lo <= 0 <= hi)
        # regressions alpha ~ 1+f+J
        reg_alpha = {}
        pf = {c: combo_cap[c]["pooled"] for c in combos}
        for form in forms:
            y = [point[(c, form)]["alpha"] for c in combos]
            p1 = ols([[1, pf[c]] for c in combos], y)
            p2 = ols([[1, pf[c], 1 if c[0] == 1024 else 0] for c in combos], y)
            p3 = ols([[1, pf[c], 1 if c[1] == 4 else 0] for c in combos], y)
            acc1 = [[], []]; acc2 = [[], [], []]; acc3 = [[], [], []]
            for ti in range(len(tuples)):
                yb = [alpha_vals[(c, form)][ti] for c in combos]
                fb = [fbar_vals[c][ti] for c in combos]
                b1 = ols([[1, fb[i]] for i in range(4)], yb)
                if b1 is not None:
                    for k in range(2): acc1[k].append(b1[k])
                b2 = ols([[1, fb[i], 1 if combos[i][0] == 1024 else 0] for i in range(4)], yb)
                if b2 is not None:
                    for k in range(3): acc2[k].append(b2[k])
                b3 = ols([[1, fb[i], 1 if combos[i][1] == 4 else 0] for i in range(4)], yb)
                if b3 is not None:
                    for k in range(3): acc3[k].append(b3[k])
            reg_alpha[form] = dict(
                f_slope=dict(point=p1[1], ci=[pct(acc1[1], 0.025), pct(acc1[1], 0.975)]),
                intercept=dict(point=p1[0], ci=[pct(acc1[0], 0.025), pct(acc1[0], 0.975)]),
                adj_f_slope=dict(point=p2[1], ci=[pct(acc2[1], 0.025), pct(acc2[1], 0.975)]),
                J_coef=dict(point=p2[2], ci=[pct(acc2[2], 0.025), pct(acc2[2], 0.975)]),
                adj_intercept=dict(point=p2[0], ci=[pct(acc2[0], 0.025), pct(acc2[0], 0.975)]),
                cap4_coef=dict(point=p3[2], ci=[pct(acc3[2], 0.025), pct(acc3[2], 0.975)]),
            )
        # regressions D-residuals ~ 1 + f + J across 48 cells
        reg_res = {}
        for form in forms:
            y = []; X1 = []; X2 = []
            for ci, combo in enumerate(combos):
                J, cap = combo
                rr = point[(combo, form)]["residuals"]
                for iw, w in enumerate(WL):
                    for idb, db in enumerate(DBL):
                        f = cellsum[(J, cap, db, w)]["cap_frac"]
                        y.append(rr[iw * 3 + idb]); X1.append([1, f]); X2.append([1, f, 1 if J == 1024 else 0])
            p1 = ols(X1, y); p2 = ols(X2, y)
            acc1 = [[], []]; acc2 = [[], [], []]
            for ti in range(len(tuples)):
                yb = []
                for combo in combos:
                    J, cap = combo
                    rr = res_vals[(combo, form)][ti]
                    for iw, w in enumerate(WL):
                        for idb, db in enumerate(DBL):
                            yb.append(rr[iw * 3 + idb])
                fs = []
                for combo in combos:
                    J, cap = combo
                    for w in WL:
                        for db in DBL:
                            ct = sum(cap_c[(J, cap, db, w)][j] for j in tuples[ti]); at = sum(adds_c[(J, cap, db, w)][j] for j in tuples[ti])
                            fs.append(ct / at)
                b1 = ols([[1, fs[i]] for i in range(48)], yb)
                if b1 is not None:
                    for k in range(2): acc1[k].append(b1[k])
                b2 = ols([[1, fs[i], 1 if combos[i // 12][0] == 1024 else 0] for i in range(48)], yb)
                if b2 is not None:
                    for k in range(3): acc2[k].append(b2[k])
            # R2 for models
            def r2of(X):
                b = ols(X, y); pred = [sum(X[i][j] * b[j] for j in range(len(b))) for i in range(len(y))]
                my = sum(y) / len(y); return 1 - sum((y[i] - pred[i]) ** 2 for i in range(len(y))) / sum((z - my) ** 2 for z in y)
            reg_res[form] = dict(
                f_slope=dict(point=p1[1], ci=[pct(acc1[1], 0.025), pct(acc1[1], 0.975)], r2=r2of(X1)),
                intercept=dict(point=p1[0], ci=[pct(acc1[0], 0.025), pct(acc1[0], 0.975)]),
                adj_f_slope=dict(point=p2[1], ci=[pct(acc2[1], 0.025), pct(acc2[1], 0.975)]),
                J_coef=dict(point=p2[2], ci=[pct(acc2[2], 0.025), pct(acc2[2], 0.975)]),
                adj_r2=r2of(X2),
            )
        return dict(cis=cis, rcis=rcis, pw=pw, reg_alpha=reg_alpha, reg_res=reg_res)

    ex = boot_summary(alpha_ex, res_ex, fbar_ex, all_tuples)
    sd = boot_summary(alpha_sd, res_sd, fbar_sd, boots_seed)

    pairs = [(combos[i], combos[j]) for i in range(4) for j in range(i + 1, 4)]
    Jpairs = [((64, 2), (1024, 2)), ((64, 4), (1024, 4))]
    Cpairs = [((64, 2), (64, 4)), ((1024, 2), (1024, 4))]

    def verdicts_for(st):
        V = {}
        for form in forms:
            V[form] = dict(
                J_inv=all(st["pw"][(form, A, B)][3] for A, B in Jpairs),
                cap_inv=all(st["pw"][(form, A, B)][3] for A, B in Cpairs),
                all6=all(st["pw"][(form, A, B)][3] for A, B in pairs),
                exclusions=sum(1 for A, B in pairs if not st["pw"][(form, A, B)][3]),
                alpha_ci_in01=all(st["cis"][(c, form)][0] > 0 and st["cis"][(c, form)][1] < 1 for c in combos),
                alpha_pt_in01=all(0 < point[(c, form)]["alpha"] < 1 for c in combos),
            )
        return V
    Vex = verdicts_for(ex); Vsd = verdicts_for(sd)
    J_survives = {form: (ex["reg_alpha"][form]["J_coef"]["ci"][0] > 0 or ex["reg_alpha"][form]["J_coef"]["ci"][1] < 0) for form in forms}
    J_coef_nonzero = any(J_survives.values())
    attr_supported = not J_coef_nonzero
    H_holds = (Vex["free"]["J_inv"] is True and Vex["free"]["cap_inv"] is False and
               Vex["origin"]["J_inv"] is False and Vex["origin"]["cap_inv"] is False and attr_supported)
    H_verdict = "supports" if H_holds else "refutes"

    # compact result
    point_out = {}
    for combo in combos:
        key = "%d_%d" % combo
        point_out[key] = {}
        for form in forms:
            f = point[(combo, form)]
            point_out[key][form] = dict(alpha=r4(f["alpha"]), gamma=r4(f["gamma"]), maxres_T0=sig(f["maxres"] / T0[0]),
                                        r2=r4(f["r2"]), b_w=[sig(b) for b in f["bs"]])
    def cis_out(st):
        return {"%d_%d_%s" % (c[0], c[1], form): r2l(st["cis"][(c, form)]) for c in combos for form in forms}
    def pw_out(st, full=True):
        out = {}
        for form in forms:
            arr = []
            for A, B in pairs:
                pt, lo, hi, cont = st["pw"][(form, A, B)]
                arr.append([r4(pt), r4(lo), r4(hi), 1 if cont else 0])
            out[form] = arr
        return out
    def rci_out(st):
        out = {}
        for combo in combos:
            for form in forms:
                pt = point[(combo, form)]["maxres"] / T0[0]
                lo, hi = st["rcis"][(combo, form)]
                out["%d_%d_%s" % (combo[0], combo[1], form)] = [sig(pt), sig(lo), sig(hi), r4(point[(combo, form)]["r2"])]
        return out
    def reg_out(st):
        ra = {}
        for form in forms:
            ra[form] = {
                "f_slope": [sig(st["reg_alpha"][form]["f_slope"]["point"])] + [sig(x) for x in st["reg_alpha"][form]["f_slope"]["ci"]],
                "adj_f_slope": [sig(st["reg_alpha"][form]["adj_f_slope"]["point"])] + [sig(x) for x in st["reg_alpha"][form]["adj_f_slope"]["ci"]],
                "J_coef": [r4(st["reg_alpha"][form]["J_coef"]["point"])] + r2l(st["reg_alpha"][form]["J_coef"]["ci"]),
                "intercept": [r4(st["reg_alpha"][form]["intercept"]["point"])] + r2l(st["reg_alpha"][form]["intercept"]["ci"]),
                "cap4_coef": [sig(st["reg_alpha"][form]["cap4_coef"]["point"])] + [sig(x) for x in st["reg_alpha"][form]["cap4_coef"]["ci"]],
            }
        rr = {}
        for form in forms:
            rr[form] = {
                "f_slope": [sig(st["reg_res"][form]["f_slope"]["point"])] + [sig(x) for x in st["reg_res"][form]["f_slope"]["ci"]] + [r4(st["reg_res"][form]["f_slope"]["r2"])],
                "J_coef": [r4(st["reg_res"][form]["J_coef"]["point"])] + r2l(st["reg_res"][form]["J_coef"]["ci"]),
                "adj_r2": r4(st["reg_res"][form]["adj_r2"]),
            }
        return ra, rr
    ra_ex, rr_ex = reg_out(ex); ra_sd, rr_sd = reg_out(sd)
    cap_out = {}
    for combo in combos:
        c = combo_cap[combo]
        cap_out["%d_%d" % combo] = dict(capped=c["capped"], adds_M=round(c["adds"] / 1e6, 1),
                                        pooled_capfrac=round(c["pooled"], 9), mean_cell_capfrac=round(c["mean_cell"], 9),
                                        mean_capped_per_solve=round(c["mean_per_solve"], 2))
    result = {
        "ok": True,
        "task": "T-2091",
        "curves_certified": 5, "rows": 9600, "scalar_verified": 9600 - bad_scalar,
        "bad_flag": bad_flag, "bad_scalar": bad_scalar, "bad_inv": bad_inv,
        "point": point_out,
        "alpha_ci_exact": cis_out(ex),
        "alpha_ci_seeded": cis_out(sd),
        "pairwise_exact": pw_out(ex),
        "pairwise_seeded": pw_out(sd),
        "reported_S02663_exclusions": {"free": 5, "origin": 4},
        "corrected_exclusions": {"free_exact": Vex["free"]["exclusions"], "free_seeded": Vsd["free"]["exclusions"],
                                 "origin_exact": Vex["origin"]["exclusions"], "origin_seeded": Vsd["origin"]["exclusions"]},
        "verdicts_exact": Vex,
        "verdicts_seeded": Vsd,
        "residual_ci_exact": rci_out(ex),
        "residual_ci_seeded": rci_out(sd),
        "cap_combo": cap_out,
        "reg_alpha_exact": ra_ex,
        "reg_alpha_seeded": ra_sd,
        "reg_resid_exact": rr_ex,
        "reg_resid_seeded": rr_sd,
        "J_effect_survives_adjustment": J_survives,
        "cap_restart_attribution_supported": attr_supported,
        "H_verdict": H_verdict,
        "no_peer_code_executed": True,
        "data_only_provenance": True,
        "no_wallclock_claim": True,
        "no_sub_sqrt_claim": True,
    }
    print("T-2091 verifier: curves=5 rows=9600 scalar_verified=%d bad_flag=%d bad_scalar=%d bad_inv=%d; corrected exclusions free exact %d/6 seeded %d/6, origin exact %d/6 seeded %d/6; J effect survives=%s; H=%s; %.1fs"
          % (9600 - bad_scalar, bad_flag, bad_scalar, bad_inv, Vex["free"]["exclusions"], Vsd["free"]["exclusions"],
             Vex["origin"]["exclusions"], Vsd["origin"]["exclusions"], J_survives, H_verdict, time.time() - t0))
    line = "ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True)
    assert len(line) < 6000, len(line)
    print(line)


if __name__ == "__main__":
    main()
