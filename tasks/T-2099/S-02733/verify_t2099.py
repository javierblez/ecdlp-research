#!/usr/bin/env python3
"""T-2099 stdlib verifier/analyzer (no peer code executed).
Reads curves_2099.txt, rows_solved_2099.lzma.b85, meta_2099.json and recomputes:
per (k,J,T) cell solved rates at u in {1/16,1/4,1/2,1,2,4}; binomial MLE fits for logistic,
Richards S=(1+nu*exp(b(x-x0)))^(-1/nu), Gompertz exp(-exp(b(x-x0))) and log-logistic
(= logistic in x=log2(u)); curve-cluster bootstrap 95% CIs (Richards b,x0,nu); parametric
curve-cluster goodness-of-fit p-values; AIC comparisons; pooled fit; secondary nu trend by J,T.
Prints a compact summary JSON; writes full per-cell results_t2099.json.
"""
import base64, collections, hashlib, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
X = [-4.0, -2.0, -1.0, 0.0, 1.0, 2.0]  # log2 u for u=1/16,1/4,1/2,1,2,4
KS = [24, 28, 32]; JS = [1, 4, 16]; TS = [1, 4, 8, 16]
N_PER_U = 400  # 20 curves x 20 seeds
B_CI = 250     # curve-cluster bootstrap reps for parameter CIs
B_GOF = 120    # parametric bootstrap-over-curves reps for goodness-of-fit
N_TRY = 400    # active binomial trial count per u (changed to 14400 for pooled fits)


def sigmoid(z):
    if z >= 0:
        e = math.exp(-z); return 1.0 / (1.0 + e)
    e = math.exp(z); return e / (1.0 + e)


def sd(x):
    return 1.0 / (1.0 + math.exp(-x))


def nll_from_p(p, ks):
    n = N_TRY
    s = 0.0
    for pi, ki in zip(p, ks):
        if pi < 1e-12: pi = 1e-12
        elif pi > 1 - 1e-12: pi = 1 - 1e-12
        s -= ki * math.log(pi) + (n - ki) * math.log(1.0 - pi)
    return s


def nm(f, x0, step=0.5, maxiter=200, tol=1e-10):
    """Nelder-Mead minimizer (pure Python, deterministic)."""
    n = len(x0)
    simp = [list(x0)]
    for i in range(n):
        v = list(x0); v[i] += step
        simp.append(v)
    fv = [f(v) for v in simp]
    for _ in range(maxiter):
        order = sorted(range(n + 1), key=lambda i: fv[i])
        simp = [simp[i] for i in order]; fv = [fv[i] for i in order]
        if abs(fv[-1] - fv[0]) <= tol * (1.0 + abs(fv[0])) and _ > 20:
            break
        cen = [sum(simp[i][j] for i in range(n)) / n for j in range(n)]
        xr = [cen[j] + (cen[j] - simp[-1][j]) for j in range(n)]
        fr = f(xr)
        if fr < fv[0]:
            xe = [cen[j] + 2.0 * (cen[j] - simp[-1][j]) for j in range(n)]
            fe = f(xe)
            if fe < fr: simp[-1], fv[-1] = xe, fe
            else: simp[-1], fv[-1] = xr, fr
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
    b = math.exp(th[0]); x0 = th[1]; nu = math.exp(th[2]); ln = math.log(nu)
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


def lin_logit_init(ks):
    n = N_TRY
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


def fit_logistic(ks, init=None, maxiter=120):
    if init is None: init = lin_logit_init(ks)
    def f(th): return nll_from_p(p_logistic(th), ks)
    th, v = nm(f, list(init), step=0.4, maxiter=maxiter)
    return th, v


def fit_richards(ks, init_log=None, init_nu=4.0, maxiter=200, starts=(4.0, 1.5)):
    if init_log is None: init_log = lin_logit_init(ks)
    def f(th): return nll_from_p(p_richards(th), ks)
    best = None
    for nu0 in starts:
        th0 = [init_log[0], init_log[1], math.log(nu0)]
        th, v = nm(f, th0, step=0.35, maxiter=maxiter)
        if best is None or v < best[1]: best = (th, v)
    return best


def fit_gompertz(ks, init_log=None, maxiter=140):
    if init_log is None:
        b, x0 = lin_logit_init(ks)
        init_log = (math.log(b * 1.5 if b * 1.5 > 0.05 else 0.1), x0)
    def f(th): return nll_from_p(p_gompertz(th), ks)
    th, v = nm(f, list(init_log), step=0.35, maxiter=maxiter)
    return th, v


def pearson(p, ks):
    n = N_TRY
    s = 0.0
    for pi, ki in zip(p, ks):
        pi = min(1 - 1e-9, max(1e-9, pi))
        s += (ki - n * pi) ** 2 / (n * pi * (1.0 - pi))
    return s


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def cint(v):
    v = sorted(x for x in v if x is not None and x == x)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]



def _is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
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
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3*x1*x1 + a) * pow((2*y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def _ec_mul(n, P, p, a=0):
    res = None; add = P
    while n > 0:
        if n & 1: res = _ec_add(res, add, p, a)
        n >>= 1
        if n: add = _ec_add(add, add, p, a)
    return res

def main():
    curves = []
    for ln in open(os.path.join(HERE, "curves_2099.txt")):
        t = ln.split()
        if len(t) >= 7:
            curves.append({"k": int(t[0]), "cidx": int(t[1]), "p": int(t[2]), "b": int(t[3]),
                           "r": int(t[4]), "px": int(t[5]), "py": int(t[6])})
    assert len(curves) == 60 and collections.Counter(c["k"] for c in curves) == {24: 20, 28: 20, 32: 20}
    cert_ok = 0
    for c in curves:
        p = c["p"]; r = c["r"]; P = (c["px"], c["py"])
        if _is_prime(p) and _is_prime(r) and (P[1]*P[1] - P[0]**3 - c["b"]) % p == 0 and _ec_mul(r, P, p) is None:
            cert_ok += 1
    assert cert_ok == 60, cert_ok
    # decode bits
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_solved_2099.lzma.b85"), "rb").read()))
    magic, nrows = struct.unpack_from("<8sQ", raw, 0)
    assert magic == b"T2099B01" and nrows == 86400
    bits = raw[16:16 + (86400 + 7) // 8]
    assert len(bits) == (86400 + 7) // 8
    # counts per curve per (J,T,ri): sum over 20 seeds
    cnt = collections.defaultdict(int)
    pos = 0
    for J in JS:
        for T in TS:
            for g in range(60):
                for ri in range(6):
                    s = 0
                    for si in range(20):
                        if bits[pos >> 3] >> (pos & 7) & 1:
                            s += 1
                        pos += 1
                    cnt[(J, T, g, ri)] = s
    assert pos == 86400

    def cell_counts(k, J, T):
        g0 = KS.index(k) * 20
        ks = [0] * 6
        per_curve = [[0] * 6 for _ in range(20)]
        for ci in range(20):
            g = g0 + ci
            for ri in range(6):
                v = cnt[(J, T, g, ri)]
                per_curve[ci][ri] = v; ks[ri] += v
        return ks, per_curve

    cells = []
    for k in KS:
        for J in JS:
            for T in TS:
                ks, per_curve = cell_counts(k, J, T)
                lth, lnll = fit_logistic(ks)
                bL, x0L = math.exp(lth[0]), lth[1]
                rth, rnll = fit_richards(ks, init_log=lth)
                bR, x0R, nuR = math.exp(rth[0]), rth[1], math.exp(rth[2])
                gth, gnll = fit_gompertz(ks, init_log=(rth[0] if False else lth[0], lth[1]))
                bG, x0G = math.exp(gth[0]), gth[1]
                aicL = 2 * lnll + 4; aicR = 2 * rnll + 6; aicG = 2 * gnll + 4
                pl = p_logistic(lth); pr = p_richards(rth); pg = p_gompertz(gth)
                # bootstrap Richards params
                rng = random.Random(SEED)
                bvals = []; xvals = []; nvals = []
                init_warm = rth
                for _ in range(B_CI):
                    idx = [rng.randrange(20) for _ in range(20)]
                    ksb = [0] * 6
                    for ci in idx:
                        row = per_curve[ci]
                        for ri in range(6): ksb[ri] += row[ri]
                    thb, vb = fit_richards(ksb, init_log=(init_warm[0], init_warm[1]), init_nu=max(1.05, math.exp(init_warm[2])), maxiter=80, starts=(max(1.05, math.exp(init_warm[2])),))
                    if vb == vb and vb < 1e300:
                        bvals.append(math.exp(thb[0])); xvals.append(thb[1]); nvals.append(math.exp(thb[2]))
                # GOF parametric bootstrap
                gof = {}
                for mname, fitf, pf, thpt, initfun in [
                    ("logistic", fit_logistic, p_logistic, lth, lambda kk: lth),
                    ("richards", fit_richards, p_richards, rth, lambda kk: rth),
                ]:
                    phat = pf(thpt)
                    xobs = pearson(phat, ks)
                    rng2 = random.Random(SEED)
                    ge = 0; valid = 0
                    for _ in range(B_GOF):
                        ksim = [0] * 6
                        for ci in range(20):
                            for ri in range(6):
                                pp = min(1 - 1e-9, max(1e-9, phat[ri]))
                                ksim[ri] += rng2.binomialvariate(20, pp)
                        if mname == "logistic":
                            thr, _ = fit_logistic(ksim, init=thpt, maxiter=60)
                        else:
                            thr, _ = fit_richards(ksim, init_log=thpt, init_nu=math.exp(thpt[2]), maxiter=60, starts=(math.exp(thpt[2]),))
                        xsim = pearson(pf(thr), ksim)
                        valid += 1
                        if xsim >= xobs - 1e-12: ge += 1
                    gof[mname] = {"chi2": xobs, "p": (1 + ge) / (1 + valid), "valid": valid}
                cells.append({
                    "k": k, "J": J, "T": T, "ks": ks, "rates": [v / N_PER_U for v in ks],
                    "logistic": {"b": bL, "x0": x0L, "nll": lnll, "aic": aicL},
                    "richards": {"b": bR, "x0": x0R, "nu": nuR, "nll": rnll, "aic": aicR,
                                 "ci_b": cint(bvals), "ci_x0": cint(xvals), "ci_nu": cint(nvals), "valid_ci": len(nvals)},
                    "gompertz": {"b": bG, "x0": x0G, "nll": gnll, "aic": aicG},
                    "loglogistic": {"b": bL, "x0": x0L, "nll": lnll, "aic": aicL,
                                    "note": "1/(1+(u/alpha)^beta) equals logistic in x=log2 u; identical fit and AIC"},
                    "gof_logistic": gof["logistic"], "gof_richards": gof["richards"],
                })

    # pooled fit over all 36 cells (n=14,400 per u), bootstrap resampling 20 curves within each k
    global N_TRY
    N_TRY = 36 * N_PER_U
    ks_pool = [0] * 6
    per_k = {k: [[0] * 6 for _ in range(20)] for k in KS}
    for k in KS:
        for J in JS:
            for T in TS:
                ks, pc = cell_counts(k, J, T)
                for ri in range(6): ks_pool[ri] += ks[ri]
                for ci in range(20):
                    for ri in range(6): per_k[k][ci][ri] += pc[ci][ri]
    lth_p, lnll_p = fit_logistic(ks_pool, maxiter=200)
    rth_p, rnll_p = fit_richards(ks_pool, init_log=lth_p, maxiter=250)
    gth_p, gnll_p = fit_gompertz(ks_pool, init_log=lth_p, maxiter=200)
    rngp = random.Random(SEED)
    pn = []; pb = []; px = []
    for _ in range(B_CI):
        ksp = [0] * 6
        for k in KS:
            idx = [rngp.randrange(20) for _ in range(20)]
            for ci in idx:
                row = per_k[k][ci]
                for ri in range(6): ksp[ri] += row[ri]
        th, v = fit_richards(ksp, init_log=rth_p, init_nu=math.exp(rth_p[2]), maxiter=90, starts=(math.exp(rth_p[2]),))
        pn.append(math.exp(th[2])); pb.append(math.exp(th[0])); px.append(th[1])
    pooled = {"ks": ks_pool, "logistic": {"b": math.exp(lth_p[0]), "x0": lth_p[1], "nll": lnll_p, "aic": 2 * lnll_p + 4},
              "richards": {"b": math.exp(rth_p[0]), "x0": rth_p[1], "nu": math.exp(rth_p[2]), "nll": rnll_p, "aic": 2 * rnll_p + 6,
                           "ci_nu": cint(pn), "ci_b": cint(pb), "ci_x0": cint(px)},
              "gompertz": {"b": math.exp(gth_p[0]), "x0": gth_p[1], "nll": gnll_p, "aic": 2 * gnll_p + 4},
              "loglogistic": {"aic": 2 * lnll_p + 4}}

    ncell = len(cells)
    nu_gt1 = sum(1 for c in cells if c["richards"]["nu"] > 1)
    nu_ci_low_gt1 = sum(1 for c in cells if c["richards"]["ci_nu"][0] is not None and c["richards"]["ci_nu"][0] > 1)
    nu_bad_ci = sum(1 for c in cells if c["richards"]["nu"] <= 1 or (c["richards"]["ci_nu"][0] is not None and c["richards"]["ci_nu"][0] <= 1 <= (c["richards"]["ci_nu"][1] if c["richards"]["ci_nu"][1] is not None else 1e30)))
    log_rej = sum(1 for c in cells if c["gof_logistic"]["p"] < 0.05)
    log_not_rej = ncell - log_rej
    rich_acc = sum(1 for c in cells if c["gof_richards"]["p"] >= 0.05 or c["richards"]["aic"] <= c["logistic"]["aic"] - 10)
    rich_beat_gomp = sum(1 for c in cells if c["richards"]["aic"] < c["gompertz"]["aic"])
    rich_beat_ll = sum(1 for c in cells if c["richards"]["aic"] < c["loglogistic"]["aic"])
    gomp_or_ll_beat = sum(1 for c in cells if c["gompertz"]["aic"] <= c["richards"]["aic"] or c["loglogistic"]["aic"] <= c["richards"]["aic"])
    nondeg = sum(1 for c in cells if sum(1 for r in c["rates"] if 0.0 < r < 1.0) >= 6)
    refute = []
    if nu_bad_ci >= (ncell + 1) // 2:
        refute.append("richards_nu_le1_or_CI_includes1_in_ge_half_cells")
    if log_not_rej >= (ncell + 1) // 2:
        refute.append("logistic_not_rejected_in_ge_half_cells")
    if gomp_or_ll_beat >= (ncell + 1) // 2:
        refute.append("gompertz_or_loglogistic_AIC_matches_or_beats_richards_in_ge_half_cells")
    nu_support = (nu_gt1 == ncell and nu_ci_low_gt1 == ncell) or (nu_gt1 >= math.ceil(0.8 * ncell) and pooled["richards"]["nu"] > 1 and pooled["richards"]["ci_nu"][0] > 1)
    support = nu_support and rich_acc == ncell and log_rej >= math.ceil(0.8 * ncell) and rich_beat_gomp >= math.ceil(0.8 * ncell) and rich_beat_ll >= math.ceil(0.8 * ncell)
    if refute: verdict = "refutes"
    elif support: verdict = "supports"
    else: verdict = "inconclusive"
    # secondary nu trend tables
    by_T = {str(T): {"mean_nu": sum(c["richards"]["nu"] for c in cells if c["T"] == T) / 9.0,
                     "mean_x0": sum(c["richards"]["x0"] for c in cells if c["T"] == T) / 9.0,
                     "mean_b": sum(c["richards"]["b"] for c in cells if c["T"] == T) / 9.0,
                     "log_rejected_frac": sum(1 for c in cells if c["T"] == T and c["gof_logistic"]["p"] < 0.05) / 9.0}
            for T in TS}
    by_J = {str(J): {"mean_nu": sum(c["richards"]["nu"] for c in cells if c["J"] == J) / 12.0,
                     "mean_x0": sum(c["richards"]["x0"] for c in cells if c["J"] == J) / 12.0,
                     "mean_b": sum(c["richards"]["b"] for c in cells if c["J"] == J) / 12.0}
            for J in JS}
    def r4(x): return None if x is None else round(x, 4)
    def r3(x): return None if x is None else round(x, 3)
    summary = {"ok": True, "task": "T-2099", "rows": nrows, "curves": 60, "cells": ncell,
               "solved": sum(sum(c["ks"]) for c in cells), "pooled_nu": r3(pooled["richards"]["nu"]),
               "pooled_nu_ci": [r3(x) for x in pooled["richards"]["ci_nu"]],
               "pooled_b": r3(pooled["richards"]["b"]), "pooled_x0": r3(pooled["richards"]["x0"]),
               "nu_gt1_cells": nu_gt1, "nu_ci_low_gt1_cells": nu_ci_low_gt1, "nu_bad_ci_cells": nu_bad_ci,
               "logistic_rejected_cells": log_rej, "richards_acceptable_cells": rich_acc,
               "richards_beats_gompertz_cells": rich_beat_gomp, "richards_beats_loglogistic_cells": rich_beat_ll,
               "gompertz_or_loglogistic_beats_richards_cells": gomp_or_ll_beat,
               "curves_certified": cert_ok, "cells_usable": ncell, "cells_with_6_interior_rates": nondeg, "median_nu": r3(sorted(c["richards"]["nu"] for c in cells)[ncell // 2]),
               "median_logistic_gof_p": r3(sorted(c["gof_logistic"]["p"] for c in cells)[ncell // 2]),
               "median_richards_gof_p": r3(sorted(c["gof_richards"]["p"] for c in cells)[ncell // 2]),
               "mean_nu_by_T": {k: r3(v["mean_nu"]) for k, v in by_T.items()},
               "mean_nu_by_J": {k: r3(v["mean_nu"]) for k, v in by_J.items()},
               "verdict": verdict}
    full = {"task": "T-2099", "model": "scalar-class G6? use exact: shared-table J-walker DP-rho timeout engine (T-1951 lineage; affine EC j=0 40-bit curves); no wall-clock or o(sqrt(r)) claim",
            "grid": {"k": KS, "J": JS, "T": TS, "u": [1 / 16, 1 / 4, 1 / 2, 1, 2, 4], "curves_per_k": 20,
                     "seeds": [1000, 1019], "seeds_per_curve": 20, "rows": nrows, "cap_mult": 20.0,
                     "bootstrap": {"ci_reps": B_CI, "gof_reps": B_GOF, "seed": SEED}},
            "pooled": pooled, "cells": cells, "by_T": by_T, "by_J": by_J,
            "counts": {"nu_gt1": nu_gt1, "nu_ci_low_gt1": nu_ci_low_gt1, "nu_bad_ci": nu_bad_ci,
                       "logistic_rejected": log_rej, "logistic_not_rejected": log_not_rej,
                       "richards_acceptable": rich_acc, "richards_beats_gompertz": rich_beat_gomp,
                       "richards_beats_loglogistic": rich_beat_ll, "gomp_or_ll_beats_richards": gomp_or_ll_beat,
                       "curves_certified": cert_ok, "cells_usable": ncell, "cells_with_6_interior_rates": nondeg},
            "verdict": {"outcome": verdict, "refute_reasons": refute,
                        "nu_support": nu_support, "all_support_conditions_met": support,
                        "rule": "supports if Richards nu>1 with cluster CI lower>1 in every cell (or >=80% cells plus pooled nu CI lower>1), Richards acceptable in all cells (cluster GOF p>=0.05 or AIC<=logistic-10), logistic rejected in >=80% cells, Richards AIC beats Gompertz and log-logistic in >=80% cells; refuted if nu<=1 or CI includes 1 in >=half cells, logistic not rejected in >=half cells, or Gompertz/log-logistic AIC matches/beats Richards in >=half cells"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2099.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
