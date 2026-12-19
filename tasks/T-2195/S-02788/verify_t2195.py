#!/usr/bin/env python3
"""T-2195 stdlib verifier/analyzer (own fresh code; no peer code executed).

Inputs shipped as data only:
  curves_2099.txt              (60 certified 24/28/32-bit j=0 curves)
  rows_solved_2099.lzma.b85    (S-02728/T-2099 packed solved bits, 86,400 rows)
  rows_solved_2153.lzma.b85    (S-02738/T-2153 packed solved bits, 76,800 rows, data only)
  rows_solved_2195.lzma.b85    (fresh T-2195 packed solved bits, 9,600 rows)
Recomputes:
  - deterministic curve certification (60/60, 20 k=32 curves)
  - data-only collation: 36-cell T-2099 logistic/Richards GOF/AIC/nu counts, 8-cell
    T-2153 4x rerun counts, combined nominal 36 and unique 30 counts (with the
    T-2099 original B=120 collation reproducing p=0.0331, dAIC=-8.68 at the lone
    (k=32,J=1,T=8) cell)
  - fresh 4x cell (k=32,J=1,T=8, 80 seeds/curve, n=1600/u) logistic, Richards,
    Gompertz and log-logistic MLE fits, curve-cluster bootstrap CIs (B=250),
    curve-cluster parametric-bootstrap GOF (B=200), 1x vs 4x comparisons,
    pre-stated supports/refutes verdict and post-hoc 36/30 collation.
Writes full results_t2195.json; prints compact summary JSON (< 6 KB).
"""
import base64, collections, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
X = [-4.0, -2.0, -1.0, 0.0, 1.0, 2.0]  # log2 u, u in {1/16,1/4,1/2,1,2,4}
KS = [24, 28, 32]; JS = [1, 4, 16]; TS = [1, 4, 8, 16]
CELLS_2153 = [(24, 16, 4), (24, 16, 8), (24, 16, 16), (28, 16, 1),
              (32, 4, 1), (32, 16, 4), (32, 16, 8), (32, 16, 16)]
B_CI = 250
B_GOF_2099 = 120
B_GOF_4X = 200


def sigmoid(z):
    if z >= 0:
        e = math.exp(-z); return 1.0 / (1.0 + e)
    e = math.exp(z); return e / (1.0 + e)


def nll_from_p(p, ks, n):
    s = 0.0
    for pi, ki in zip(p, ks):
        if pi < 1e-12: pi = 1e-12
        elif pi > 1.0 - 1e-12: pi = 1.0 - 1e-12
        s -= ki * math.log(pi) + (n - ki) * math.log(1.0 - pi)
    return s


def nm(f, x0, step=0.5, maxiter=200, tol=1e-10):
    n = len(x0)
    simp = [list(x0)]
    for i in range(n):
        v = list(x0); v[i] += step
        simp.append(v)
    fv = [f(v) for v in simp]
    for it in range(maxiter):
        order = sorted(range(n + 1), key=lambda i: fv[i])
        simp = [simp[i] for i in order]; fv = [fv[i] for i in order]
        if abs(fv[-1] - fv[0]) <= tol * (1.0 + abs(fv[0])) and it > 20:
            break
        cen = [sum(simp[i][j] for i in range(n)) / n for j in range(n)]
        xr = [cen[j] + (cen[j] - simp[-1][j]) for j in range(n)]
        fr = f(xr)
        if fr < fv[0]:
            xe = [cen[j] + 2.0 * (cen[j] - simp[-1][j]) for j in range(n)]
            fe = f(xe)
            if fe < fr:
                simp[-1], fv[-1] = xe, fe
            else:
                simp[-1], fv[-1] = xr, fr
        elif fr < fv[-2]:
            simp[-1], fv[-1] = xr, fr
        else:
            xc = [cen[j] + 0.5 * (simp[-1][j] - cen[j]) for j in range(n)]
            fc = f(xc)
            if fc < fv[-1]:
                simp[-1], fv[-1] = xc, fc
            else:
                for i in range(1, n + 1):
                    simp[i] = [simp[0][j] + 0.5 * (simp[i][j] - simp[0][j]) for j in range(n)]
                    fv[i] = f(simp[i])
    order = min(range(n + 1), key=lambda i: fv[i])
    return simp[order], fv[order]


def p_logistic(th):
    b = math.exp(th[0]); x0 = th[1]
    return [sigmoid(-b * (x - x0)) for x in X]


def p_richards(th):
    b = math.exp(th[0]); x0 = th[1]; nu = math.exp(th[2])
    out = []
    for x in X:
        z = b * (x - x0)
        if z > 0:
            l1 = z + math.log(nu + math.exp(-z))
        else:
            l1 = math.log1p(nu * math.exp(z))
        out.append(math.exp(-l1 / nu))
    return out


def p_gompertz(th):
    b = math.exp(th[0]); x0 = th[1]
    return [math.exp(-math.exp(max(-30.0, min(30.0, b * (x - x0))))) for x in X]


def lin_logit_init(ks, n):
    ys = []
    for ki in ks:
        p = (ki + 0.5) / (n + 1.0)
        ys.append(math.log(p / (1.0 - p)))
    mx = sum(X) / 6.0; my = sum(ys) / 6.0
    den = sum((x - mx) ** 2 for x in X)
    m = sum((x - mx) * (y - my) for x, y in zip(X, ys)) / den
    c = my - m * mx
    if m < -0.05:
        b = -m; x0 = c / b
    else:
        b = 1.0; x0 = 0.0
    return math.log(max(0.05, min(50.0, b))), x0


def fit_logistic(ks, n, init=None, maxiter=120):
    if init is None: init = lin_logit_init(ks, n)
    def f(th): return nll_from_p(p_logistic(th), ks, n)
    return nm(f, list(init), step=0.4, maxiter=maxiter)


def fit_richards(ks, n, init_log=None, init_nu=4.0, maxiter=200, starts=(4.0, 1.5)):
    if init_log is None: init_log = lin_logit_init(ks, n)
    def f(th): return nll_from_p(p_richards(th), ks, n)
    best = None
    for nu0 in starts:
        th0 = [init_log[0], init_log[1], math.log(nu0)]
        th, v = nm(f, th0, step=0.35, maxiter=maxiter)
        if best is None or v < best[1]: best = (th, v)
    return best


def fit_gompertz(ks, n, init_log=None, maxiter=140):
    if init_log is None:
        b, x0 = lin_logit_init(ks, n)
        init_log = (math.log(b * 1.5 if b * 1.5 > 0.05 else 0.1), x0)
    def f(th): return nll_from_p(p_gompertz(th), ks, n)
    return nm(f, list(init_log), step=0.35, maxiter=maxiter)


def pearson(p, ks, n):
    s = 0.0
    for pi, ki in zip(p, ks):
        pi = min(1.0 - 1e-9, max(1e-9, pi))
        s += (ki - n * pi) ** 2 / (n * pi * (1.0 - pi))
    return s


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1.0 - f) + v[min(lo + 1, len(v) - 1)] * f


def cint(v):
    v = sorted(x for x in v if x is not None and x == x)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def _is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True


def _ec_add(P, Q, p, a=0):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def _ec_mul(n, P, p, a=0):
    res = None; add = P
    while n > 0:
        if n & 1: res = _ec_add(res, add, p, a)
        n >>= 1
        if n: add = _ec_add(add, add, p, a)
    return res


def decode_pack(fname, magic, nrows, bitorder):
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, fname), "rb").read()))
    mg, nr = struct.unpack_from("<8sQ", raw, 0)
    assert mg == magic and nr == nrows, (mg, nr)
    nbytes = (nrows + 7) // 8
    bits = raw[16:16 + nbytes]
    assert len(bits) == nbytes
    def bit(pos):
        return (bits[pos >> 3] >> (pos & 7)) & 1
    return bits, bit


def analyze_cell(per_curve, n_per_curve, b_ci, b_gof, seed=SEED, do_gompertz=True):
    assert len(per_curve) == 20 and all(len(r) == 6 for r in per_curve)
    n_try = 20 * n_per_curve
    ks = [sum(per_curve[ci][ri] for ci in range(20)) for ri in range(6)]
    lth, lnll = fit_logistic(ks, n_try)
    rth, rnll = fit_richards(ks, n_try, init_log=lth)
    gth, gnll = fit_gompertz(ks, n_try, init_log=lth) if do_gompertz else (None, None)
    bL, x0L = math.exp(lth[0]), lth[1]
    bR, x0R, nuR = math.exp(rth[0]), rth[1], math.exp(rth[2])
    aicL = 2.0 * lnll + 4.0
    aicR = 2.0 * rnll + 6.0
    aicG = (2.0 * gnll + 4.0) if do_gompertz else None
    # curve-cluster bootstrap CI for Richards parameters
    rng = random.Random(seed)
    bvals = []; xvals = []; nvals = []
    for _ in range(b_ci):
        idx = [rng.randrange(20) for _ in range(20)]
        ksb = [0] * 6
        for ci in idx:
            row = per_curve[ci]
            for ri in range(6): ksb[ri] += row[ri]
        thb, vb = fit_richards(ksb, n_try, init_log=(rth[0], rth[1]),
                               init_nu=max(1.05, math.exp(rth[2])), maxiter=80,
                               starts=(max(1.05, math.exp(rth[2])),))
        if vb == vb and vb < 1e300:
            bvals.append(math.exp(thb[0])); xvals.append(thb[1]); nvals.append(math.exp(thb[2]))
    # parametric curve-cluster bootstrap GOF for logistic and Richards
    gof = {}
    for mname, pf, thpt in [("logistic", p_logistic, lth), ("richards", p_richards, rth)]:
        phat = pf(thpt)
        xobs = pearson(phat, ks, n_try)
        rng2 = random.Random(seed)
        ge = 0; valid = 0
        for _ in range(b_gof):
            ksim = [0] * 6
            for ci in range(20):
                for ri in range(6):
                    pp = min(1.0 - 1e-9, max(1e-9, phat[ri]))
                    ksim[ri] += rng2.binomialvariate(n_per_curve, pp)
            if mname == "logistic":
                thr, _ = fit_logistic(ksim, n_try, init=thpt, maxiter=60)
            else:
                thr, _ = fit_richards(ksim, n_try, init_log=thpt, init_nu=math.exp(thpt[2]),
                                      maxiter=60, starts=(math.exp(thpt[2]),))
            xsim = pearson(pf(thr), ksim, n_try)
            valid += 1
            if xsim >= xobs - 1e-12: ge += 1
        gof[mname] = {"chi2": xobs, "p": (1 + ge) / (1 + valid), "valid": valid, "ge": ge}
    return {
        "ks": ks, "rates": [v / n_try for v in ks], "n_per_u": n_try, "seeds_per_curve": n_per_curve,
        "logistic": {"b": bL, "x0": x0L, "nll": lnll, "aic": aicL},
        "richards": {"b": bR, "x0": x0R, "nu": nuR, "nll": rnll, "aic": aicR,
                     "ci_b": cint(bvals), "ci_x0": cint(xvals), "ci_nu": cint(nvals),
                     "valid_ci": len(nvals)},
        "gompertz": ({"b": math.exp(gth[0]), "x0": gth[1], "nll": gnll, "aic": aicG} if do_gompertz else None),
        "loglogistic": {"b": bL, "x0": x0L, "nll": lnll, "aic": aicL,
                        "note": "equals logistic in x=log2 u; identical fit and AIC"},
        "gof_logistic": gof["logistic"], "gof_richards": gof["richards"],
    }


def log_rejected(c):
    return c["gof_logistic"]["p"] < 0.05


def rich_acceptable(c):
    return c["gof_richards"]["p"] >= 0.05 or c["richards"]["aic"] <= c["logistic"]["aic"] - 10.0


def nu_ci_low_gt1(c):
    ci = c["richards"]["ci_nu"]
    return c["richards"]["nu"] > 1.0 and ci[0] is not None and ci[0] > 1.0


def rich_beats_gomp(c):
    return c["gompertz"] is not None and c["richards"]["aic"] < c["gompertz"]["aic"]


def rich_beats_ll(c):
    return c["richards"]["aic"] < c["loglogistic"]["aic"]


def r4(x): return None if x is None else round(x, 4)
def r3(x): return None if x is None else round(x, 3)


def main():
    # --- curves and certification ---
    curves = []
    for ln in open(os.path.join(HERE, "curves_2099.txt"), encoding="utf-8"):
        t = ln.split()
        if len(t) >= 7:
            curves.append({"k": int(t[0]), "cidx": int(t[1]), "p": int(t[2]), "b": int(t[3]),
                           "r": int(t[4]), "px": int(t[5]), "py": int(t[6])})
    assert len(curves) == 60 and collections.Counter(c["k"] for c in curves) == {24: 20, 28: 20, 32: 20}
    cert_ok = 0; cert_k32 = 0
    for c in curves:
        p = c["p"]; r = c["r"]; P = (c["px"], c["py"])
        ok = _is_prime(p) and _is_prime(r) and (P[1] * P[1] - P[0] ** 3 - c["b"]) % p == 0 and _ec_mul(r, P, p) is None
        if ok:
            cert_ok += 1
            if c["k"] == 32: cert_k32 += 1
    assert cert_ok == 60 and cert_k32 == 20, (cert_ok, cert_k32)

    # --- decode data-only T-2099 pack (86,400 rows) ---
    bits2099, bit2099 = decode_pack("rows_solved_2099.lzma.b85", b"T2099B01", 86400, "J,T,g,ri,seed")
    pos = 0
    pc2099 = {}
    for J in JS:
        for T in TS:
            for k in KS:
                pc2099[(k, J, T)] = [[0] * 6 for _ in range(20)]
    g_to_kg = [(c["k"], c["cidx"]) for c in curves]
    k_count = {k: 0 for k in KS}
    for J in JS:
        for T in TS:
            for g in range(60):
                k, cidx = g_to_kg[g]
                for ri in range(6):
                    s = 0
                    for si in range(20):
                        if bit2099(pos): s += 1
                        pos += 1
                    pc2099[(k, J, T)][cidx][ri] = s
    assert pos == 86400
    solved_2099 = sum(sum(r) for pc in pc2099.values() for r in pc)

    # --- decode data-only T-2153 pack (76,800 rows) ---
    bits2153, bit2153 = decode_pack("rows_solved_2153.lzma.b85", b"T2153B01", 76800, "cell,cidx,ri,seed")
    pos = 0
    pc2153 = {key: [[0] * 6 for _ in range(20)] for key in CELLS_2153}
    for key in CELLS_2153:
        for cidx in range(20):
            for ri in range(6):
                s = 0
                for si in range(80):
                    if bit2153(pos): s += 1
                    pos += 1
                pc2153[key][cidx][ri] = s
    assert pos == 76800
    solved_2153 = sum(sum(r) for pc in pc2153.values() for r in pc)

    # --- decode fresh T-2195 pack (9,600 rows) ---
    bits2195, bit2195 = decode_pack("rows_solved_2195.lzma.b85", b"T2195B01", 9600, "cidx,ri,seed")
    pos = 0
    pc2195 = [[0] * 6 for _ in range(20)]
    for cidx in range(20):
        for ri in range(6):
            s = 0
            for si in range(80):
                if bit2195(pos): s += 1
                pos += 1
            pc2195[cidx][ri] = s
    assert pos == 9600
    solved_2195 = sum(sum(r) for r in pc2195)

    # --- data-only T-2099 36-cell fits at original B_gof=120 for exact collation ---
    cells_2099 = {}
    for k in KS:
        for J in JS:
            for T in TS:
                cells_2099[(k, J, T)] = analyze_cell(pc2099[(k, J, T)], 20, B_CI, B_GOF_2099, SEED)

    vec2099 = {key: tuple(c["ks"]) for key, c in cells_2099.items()}
    groups_2099 = collections.defaultdict(list)
    for key in sorted(vec2099):
        groups_2099[vec2099[key]].append(key)
    unique_2099_reps = [v[0] for v in groups_2099.values()]
    base_counts = {
        "nominal_cells": 36,
        "logistic_rejected": sum(1 for c in cells_2099.values() if log_rejected(c)),
        "richards_acceptable": sum(1 for c in cells_2099.values() if rich_acceptable(c)),
        "nu_gt1_ci_low_gt1": sum(1 for c in cells_2099.values() if nu_ci_low_gt1(c)),
        "richards_beats_gompertz": sum(1 for c in cells_2099.values() if rich_beats_gomp(c)),
        "richards_beats_loglogistic": sum(1 for c in cells_2099.values() if rich_beats_ll(c)),
        "unique_outcome_cells": len(groups_2099),
        "logistic_rejected_unique": sum(1 for key in unique_2099_reps if log_rejected(cells_2099[key])),
        "richards_acceptable_unique": sum(1 for key in unique_2099_reps if rich_acceptable(cells_2099[key])),
        "nu_ci_low_gt1_unique": sum(1 for key in unique_2099_reps if nu_ci_low_gt1(cells_2099[key])),
    }
    duplicate_groups = [v for v in groups_2099.values() if len(v) > 1]
    lone = cells_2099[(32, 1, 8)]
    lone_stats = {
        "cell": [32, 1, 8],
        "rates_1x": [r4(v) for v in lone["rates"]],
        "nu": r4(lone["richards"]["nu"]),
        "nu_ci": [r4(x) for x in lone["richards"]["ci_nu"]],
        "chi2_logistic": r4(lone["gof_logistic"]["chi2"]),
        "p_logistic_B120": r4(lone["gof_logistic"]["p"]),
        "chi2_richards": r4(lone["gof_richards"]["chi2"]),
        "p_richards_B120": r4(lone["gof_richards"]["p"]),
        "aic_richards_minus_logistic": r4(lone["richards"]["aic"] - lone["logistic"]["aic"]),
        "logistic_rejected": log_rejected(lone), "richards_acceptable": rich_acceptable(lone),
    }

    # --- data-only T-2153 8-cell rerun fits at B_gof=200 ---
    cells_2153 = {key: analyze_cell(pc2153[key], 80, B_CI, B_GOF_4X, SEED) for key in CELLS_2153}
    vec2153 = {key: tuple(c["ks"]) for key, c in cells_2153.items()}
    groups_2153 = collections.defaultdict(list)
    for key in CELLS_2153:
        groups_2153[vec2153[key]].append(key)
    t2153_counts = {
        "nominal_cells": 8,
        "unique_outcome_cells": len(groups_2153),
        "logistic_rejected": sum(1 for c in cells_2153.values() if log_rejected(c)),
        "richards_acceptable": sum(1 for c in cells_2153.values() if rich_acceptable(c)),
        "nu_gt1_ci_low_gt1": sum(1 for c in cells_2153.values() if nu_ci_low_gt1(c)),
        "richards_beats_gompertz": sum(1 for c in cells_2153.values() if rich_beats_gomp(c)),
        "richards_beats_loglogistic": sum(1 for c in cells_2153.values() if rich_beats_ll(c)),
    }

    # --- combined nominal 36-cell collation (T-2153 replaces its 8 cells) ---
    combined = {}
    for key in cells_2099:
        combined[key] = (cells_2153[key] if key in cells_2153 else cells_2099[key])
    def counts_of(cellmap, keys):
        return {
            "cells": len(keys),
            "logistic_rejected": sum(1 for key in keys if log_rejected(cellmap[key])),
            "richards_acceptable": sum(1 for key in keys if rich_acceptable(cellmap[key])),
            "nu_gt1_ci_low_gt1": sum(1 for key in keys if nu_ci_low_gt1(cellmap[key])),
            "richards_beats_gompertz": sum(1 for key in keys if rich_beats_gomp(cellmap[key])),
            "richards_beats_loglogistic": sum(1 for key in keys if rich_beats_ll(cellmap[key])),
        }
    coll_nominal = counts_of(combined, sorted(combined))
    # unique outcome vectors after replacement
    vec_comb = {}
    for key in cells_2099:
        vec_comb[key] = vec2153[key] if key in cells_2153 else vec2099[key]
    groups_comb = collections.defaultdict(list)
    for key in sorted(vec_comb):
        groups_comb[vec_comb[key]].append(key)
    reps_comb = [v[0] for v in groups_comb.values()]
    coll_unique = counts_of(combined, reps_comb)
    coll_unique["unique_outcome_cells"] = len(groups_comb)

    # --- fresh 4x T-2195 cell and matched 1x B=200 baseline ---
    fresh = analyze_cell(pc2195, 80, B_CI, B_GOF_4X, SEED)
    focal_1x_b200 = analyze_cell(pc2099[(32, 1, 8)], 20, B_CI, B_GOF_4X, SEED)
    focal_1x_b120 = lone

    dAIC_fresh = fresh["richards"]["aic"] - fresh["logistic"]["aic"]
    dAIC_gomp = fresh["richards"]["aic"] - fresh["gompertz"]["aic"]
    dAIC_ll = fresh["richards"]["aic"] - fresh["loglogistic"]["aic"]
    rich_acc_4x = rich_acceptable(fresh)
    nu_ok_4x = nu_ci_low_gt1(fresh)
    nu_ci4 = fresh["richards"]["ci_nu"]
    ci_includes1_4x = (fresh["richards"]["nu"] <= 1.0) or (nu_ci4[0] is None or nu_ci4[1] is None) or (nu_ci4[0] <= 1.0 <= nu_ci4[1])
    refute_reasons = []
    if not rich_acc_4x:
        refute_reasons.append("richards_unacceptable_by_both_branches_at_4x")
    if ci_includes1_4x:
        refute_reasons.append("nu_le1_or_CI_includes1_at_4x")
    supports = rich_acc_4x and nu_ok_4x and rich_beats_gomp(fresh) and rich_beats_ll(fresh)
    if refute_reasons:
        verdict = "refutes"
    elif supports:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    # --- post-hoc collation including fresh T-2195 4x cell for (32,1,8) ---
    post = dict(combined)
    post[(32, 1, 8)] = fresh
    post_nominal = counts_of(post, sorted(post))
    vec_post = dict(vec_comb)
    vec_post[(32, 1, 8)] = tuple(fresh["ks"])
    groups_post = collections.defaultdict(list)
    for key in sorted(vec_post):
        groups_post[vec_post[key]].append(key)
    reps_post = [v[0] for v in groups_post.values()]
    post_unique = counts_of(post, reps_post)
    post_unique["unique_outcome_cells"] = len(groups_post)

    def cell_compact(c):
        lr = c["richards"]["aic"] - c["logistic"]["aic"]
        return {
            "ks": c["ks"], "rates": [r4(v) for v in c["rates"]], "n_per_u": c["n_per_u"],
            "logistic": {"b": r4(c["logistic"]["b"]), "x0": r4(c["logistic"]["x0"]), "aic": r4(c["logistic"]["aic"])},
            "richards": {"b": r4(c["richards"]["b"]), "x0": r4(c["richards"]["x0"]), "nu": r4(c["richards"]["nu"]),
                         "aic": r4(c["richards"]["aic"]), "ci_nu": [r4(x) for x in c["richards"]["ci_nu"]]},
            "gompertz": ({"b": r4(c["gompertz"]["b"]), "x0": r4(c["gompertz"]["x0"]), "aic": r4(c["gompertz"]["aic"])} if c["gompertz"] else None),
            "dAIC_richards_minus_logistic": r4(lr),
            "dAIC_richards_minus_gompertz": r4(c["richards"]["aic"] - c["gompertz"]["aic"]) if c["gompertz"] else None,
            "dAIC_richards_minus_loglogistic": r4(c["richards"]["aic"] - c["loglogistic"]["aic"]),
            "gof_logistic": {"chi2": r4(c["gof_logistic"]["chi2"]), "p": r4(c["gof_logistic"]["p"]), "ge": c["gof_logistic"]["ge"], "B": c["gof_logistic"]["valid"]},
            "gof_richards": {"chi2": r4(c["gof_richards"]["chi2"]), "p": r4(c["gof_richards"]["p"]), "ge": c["gof_richards"]["ge"], "B": c["gof_richards"]["valid"]},
            "richards_acceptable": rich_acceptable(c), "logistic_rejected": log_rejected(c),
            "nu_gt1_ci_low_gt1": nu_ci_low_gt1(c),
        }

    fresh_c = cell_compact(fresh)
    base_b200_c = cell_compact(focal_1x_b200)
    summary = {
        "ok": True, "task": "T-2195", "curves_certified": cert_ok, "k32_curves_certified": cert_k32,
        "fresh_rows": 9600, "fresh_solved_verified": solved_2195, "fresh_seeds": [3000, 3079],
        "fresh_n_per_u": 1600, "fresh_cell": [32, 1, 8],
        "fresh_4x": fresh_c,
        "baseline_1x_B200": base_b200_c,
        "fresh_verdict_inputs": {
            "richards_acceptable": rich_acc_4x, "nu_gt1_ci_low_gt1": nu_ok_4x,
            "richards_beats_gompertz": rich_beats_gomp(fresh), "richards_beats_loglogistic": rich_beats_ll(fresh),
            "nu_ci_includes_or_below_1": ci_includes1_4x, "supports": supports,
            "refute_reasons": refute_reasons, "verdict": verdict,
        },
        "dataonly_collation": {
            "t2099_solved": solved_2099, "t2153_solved": solved_2153,
            "t2099_counts": base_counts, "t2153_counts": t2153_counts,
            "combined_nominal": coll_nominal, "combined_unique": coll_unique,
            "lone_1x_cell": lone_stats,
        },
        "posthoc_with_fresh": {"nominal": post_nominal, "unique": post_unique},
    }
    # guard summary size < 6 KB
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)

    full = {
        "task": "T-2195",
        "model": "timeout DP-rho scalar walk on 24/28/32-bit j=0 prime-order curves, W=64 shared table, cap B=20*sqrt(pi*r/2); no wall-clock or o(sqrt(r)) claim",
        "curves": {"certified": cert_ok, "k32_certified": cert_k32, "total": 60},
        "engine_and_pack": {"engine": "engine_2195.rs (own T-2099/T-2153 lineage)", "fresh_seeds": [3000, 3079],
                            "seeds_per_curve": 80, "fresh_rows": 9600, "fresh_solved_verified": solved_2195,
                            "n_per_u": 1600, "u": [1/16, 1/4, 1/2, 1, 2, 4], "x_log2_u": X,
                            "cap_mult": 20.0, "W": 64, "cell": {"k": 32, "J": 1, "T": 8}},
        "settings": {"B_ci": B_CI, "B_gof_t2099": B_GOF_2099, "B_gof_4x": B_GOF_4X, "seed": SEED},
        "fresh_4x": fresh, "baseline_1x_B200": focal_1x_b200, "baseline_1x_B120": focal_1x_b120,
        "fresh_changes_1x_to_4x": {
            "chi2_logistic_1x_B200": focal_1x_b200["gof_logistic"]["chi2"], "chi2_logistic_4x": fresh["gof_logistic"]["chi2"],
            "chi2_ratio": fresh["gof_logistic"]["chi2"] / focal_1x_b200["gof_logistic"]["chi2"],
            "p_logistic_1x_B200": focal_1x_b200["gof_logistic"]["p"], "p_logistic_4x": fresh["gof_logistic"]["p"],
            "p_richards_1x_B200": focal_1x_b200["gof_richards"]["p"], "p_richards_4x": fresh["gof_richards"]["p"],
            "nu_1x": focal_1x_b200["richards"]["nu"], "nu_4x": fresh["richards"]["nu"],
            "nu_ci_low_1x": focal_1x_b200["richards"]["ci_nu"][0], "nu_ci_low_4x": fresh["richards"]["ci_nu"][0],
            "dAIC_1x": focal_1x_b200["richards"]["aic"] - focal_1x_b200["logistic"]["aic"],
            "dAIC_4x": dAIC_fresh, "dAIC_vs_gompertz_4x": dAIC_gomp, "dAIC_vs_loglogistic_4x": dAIC_ll,
            "n_per_u_1x": 400, "n_per_u_4x": 1600,
        },
        "verdict": {"outcome": verdict, "supports": supports, "refute_reasons": refute_reasons,
                    "support_conditions": {"richards_acceptable": rich_acc_4x, "nu_gt1_ci_low_gt1": nu_ok_4x,
                                           "richards_beats_gompertz": rich_beats_gomp(fresh),
                                           "richards_beats_loglogistic": rich_beats_ll(fresh)},
                    "rule": "supports at 4x if Richards acceptable (GOF p>=0.05 or AIC <= logistic AIC -10), nu>1 with curve-bootstrap 95% CI lower>1, and Richards AIC beats Gompertz and log-logistic; refuted if Richards unacceptable by both branches (p<0.05 and AIC > logistic-10) or nu<=1/CI includes 1"},
        "dataonly_collation": {
            "t2099_solved": solved_2099, "t2153_solved": solved_2153,
            "t2099_cells": {"%d,%d,%d" % key: val for key, val in sorted(cells_2099.items())},
            "t2153_cells": {"%d,%d,%d" % key: val for key, val in sorted(cells_2153.items())},
            "t2099_counts": base_counts, "t2099_duplicate_groups": duplicate_groups,
            "t2153_counts": t2153_counts, "combined_nominal": coll_nominal, "combined_unique": coll_unique,
            "lone_1x_cell": lone_stats,
        },
        "posthoc_with_fresh": {"nominal": post_nominal, "unique": post_unique},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2195.json"), "w", encoding="ascii"),
              separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
