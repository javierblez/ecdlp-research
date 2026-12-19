#!/usr/bin/env python3
"""T-2038 fresh stdlib verifier and cross-limb reconciliation analysis (no peer code executed).
Reads as DATA only:
  rows2012.json          (S-02586 / T-2012 artifact: 2-limb k=64..128 PM/Montgomery medians, 90% empirical intervals, Jacobian cycles, primes)
  rows_t2018.zlib.b64    (S-02594 / T-2018 artifact: custom bit-packed 61-repeat rows for k=129..256, 3/4 limbs, metrics mul/sqr/inv/madd/dbl)
  params_t2018.json      (S-02594 / T-2018 artifact: k, n_limbs, sparse exponent a, p_pm and p_dense)
Steps: reproduce per-k PM/Montgomery ratios (and intervals for S-02594 via own bootstrap), confirm the
sparse-prime form p_pm = 2^k - 2^a - 1, pool 12 log-ratio points, fit H1 (limb-boundary step at
128->129), H2 (continuous k and log k trends) and H3 (sparse exponent a), with OLS/WLS coefficients,
SEs, RMSE, AICc/BIC, residual tests, boundary jump with bootstrap interval, and correlate Jacobian
madd/dbl ratios with field-mul ratios. Prints full JSON and compact ECDLP_RESULT_JSON line.
"""
import base64, json, math, os, random, statistics, struct, sys, zlib

KS234 = [129, 160, 192, 224, 256]
LIBS = ["pm", "mont"]
METRICS = ["mul", "sqr", "inv", "madd", "dbl"]
REPS = 61
BOOT = 2000
SEED = 20261219
Z90 = 1.6448536269514722


def decode_2018(path):
    blob = zlib.decompress(base64.b64decode(open(path, "rb").read()))
    pos = 0
    data = {}
    for k in KS234:
        for lib in LIBS:
            for m in METRICS:
                mn, nb = struct.unpack_from("<IB", blob, pos); pos += 5
                vals = []; acc = 0; nbits = 0
                while len(vals) < REPS:
                    acc |= blob[pos] << nbits; pos += 1; nbits += 8
                    while nbits >= nb and len(vals) < REPS:
                        vals.append(mn + (acc & ((1 << nb) - 1))); acc >>= nb; nbits -= nb
                data.setdefault(k, {}).setdefault(lib, {})[m] = vals
    assert pos == len(blob)
    return data


def pct(v, q):
    pos = q * (len(v) - 1); lo = int(math.floor(pos)); hi = min(len(v) - 1, lo + 1); fr = pos - lo
    return v[lo] * (1 - fr) + v[hi] * fr


def ols(X, y, w=None):
    """Weighted least squares with intercept included in each row of X. Returns beta, se, sse, n, p."""
    n = len(y); p = len(X[0])
    if w is None:
        w = [1.0] * n
    XtWX = [[sum(w[i] * X[i][a] * X[i][b] for i in range(n)) for b in range(p)] for a in range(p)]
    XtWy = [sum(w[i] * X[i][a] * y[i] for i in range(n)) for a in range(p)]
    # Gauss-Jordan inverse
    A = [row[:] + [1.0 if i == j else 0.0 for j in range(p)] for i, row in enumerate(XtWX)]
    for c in range(p):
        piv = max(range(c, p), key=lambda r: abs(A[r][c]))
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [v / pv for v in A[c]]
        for r in range(p):
            if r != c and A[r][c] != 0.0:
                f = A[r][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(2 * p)]
    inv = [row[p:] for row in A]
    beta = [sum(inv[a][b] * XtWy[b] for b in range(p)) for a in range(p)]
    resid = [y[i] - sum(beta[a] * X[i][a] for a in range(p)) for i in range(n)]
    if w == [1.0] * n:
        sse = sum(r * r for r in resid)
        s2 = sse / (n - p) if n > p else 0.0
        se = [math.sqrt(max(0.0, s2 * inv[a][a])) for a in range(p)]
    else:
        sse = sum(w[i] * resid[i] * resid[i] for i in range(n))
        se = [math.sqrt(max(0.0, inv[a][a])) for a in range(p)]
    return beta, se, sse, resid


def rmse(resid):
    return math.sqrt(sum(r * r for r in resid) / len(resid))


def aicc_bic(sse, n, p):
    s2 = max(sse / n, 1e-300)
    aic = n * math.log(s2) + 2 * p
    aicc = aic + (2 * p * (p + 1)) / (n - p - 1) if n - p - 1 > 0 else float("inf")
    bic = n * math.log(s2) + p * math.log(n)
    return aicc, bic


def pearson(x, y):
    mx = sum(x) / len(x); my = sum(y) / len(y)
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    den = math.sqrt(sum((a - mx) ** 2 for a in x) * sum((b - my) ** 2 for b in y))
    return num / den if den else 0.0


def rank(v):
    s = sorted(range(len(v)), key=lambda i: v[i])
    r = [0.0] * len(v)
    for pos, i in enumerate(s):
        r[i] = pos + 1.0
    return r


def spearman(x, y):
    return pearson(rank(x), rank(y))


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    r12 = json.load(open(os.path.join(here, "rows2012.json"), encoding="utf-8"))
    P = json.load(open(os.path.join(here, "params_t2018.json"), encoding="utf-8"))
    d18 = decode_2018(os.path.join(here, "rows_t2018.zlib.b64"))
    med = statistics.median
    # ---- S-02586 2-limb
    cells = {}
    for i, k in enumerate(r12["k"]):
        cells.setdefault(k, {})[r12["type"][i]] = {key: r12[key][i] for key in ("mul_med_cyc", "alpha", "jac_madd_cyc", "jac_dbl_cyc", "S_over_M", "I_over_M")}
    shipped_ratio = {x["k"]: x for x in r12["ratios"]}
    pts = []
    max_rel_12 = 0.0
    for k in sorted(set(r12["k"])):
        pmc = cells[k]["pm"]["mul_med_cyc"]; mtc = cells[k]["mont"]["mul_med_cyc"]
        ratio = pmc / mtc
        sh = shipped_ratio[k]
        rel = abs(ratio - sh["med"]) / sh["med"]
        max_rel_12 = max(max_rel_12, rel)
        phex = r12["primes"]["pm"][str(k)]
        p = int(phex, 16)
        a = ((1 << k) - 1 - p).bit_length() - 1
        assert p == (1 << k) - (1 << a) - 1
        lo, hi = sh["lo"], sh["hi"]
        se = (math.log(hi) - math.log(lo)) / (2 * Z90)
        pts.append({"k": k, "n": 2, "a": a, "src": "S-02586", "ratio": ratio, "lo": lo, "hi": hi, "ci_kind": "90% empirical (5th,95th pct of 61 paired repeats)",
                    "log_ratio": math.log(ratio), "se": se, "alpha": cells[k]["pm"]["alpha"]})
    # ---- S-02594 3/4-limb
    rng = random.Random(SEED)
    boot_log = {}
    max_rel_18 = 0.0; ci_match = 0
    pub_mul = {"129": 0.7742, "160": 0.9108, "192": 0.4138, "224": 0.7932, "256": 0.3842}
    pub_ci = {"129": [0.767, 0.7812], "160": [0.9037, 0.9108], "192": [0.4113, 0.4163], "224": [0.7915, 0.7953], "256": [0.3828, 0.386]}
    pub_madd = {"129": 0.8682, "160": 0.9535, "192": 0.6405, "224": 0.8941, "256": 0.567}
    pub_dbl = {"129": 0.9431, "160": 0.9989, "192": 0.6895, "224": 0.9149, "256": 0.6266}
    for k in KS234:
        e = P[str(k)]
        a = e["a"]; n = e["n_limbs"]
        assert e["p_pm"] == (1 << k) - (1 << a) - 1
        assert n == (k + 63) // 64 and e["n_limbs"] == n
        pm_mul = d18[k]["pm"]["mul"]; mt_mul = d18[k]["mont"]["mul"]; assert len(pm_mul) == REPS and len(mt_mul) == REPS
        ratio = med(pm_mul) / med(mt_mul)
        max_rel_18 = max(max_rel_18, abs(ratio - pub_mul[str(k)]) / pub_mul[str(k)])
        bl = []
        for _ in range(BOOT):
            sa = [pm_mul[rng.randrange(REPS)] for _ in range(REPS)]
            sb = [mt_mul[rng.randrange(REPS)] for _ in range(REPS)]
            bl.append(math.log(med(sa) / med(sb)))
        bs = sorted(bl)
        lo = math.exp(pct(bs, 0.025)); hi = math.exp(pct(bs, 0.975))
        boot_log[k] = bl
        if lo - 0.0008 <= pub_ci[str(k)][0] <= hi + 0.0008 and lo - 0.0008 <= pub_ci[str(k)][1] <= hi + 0.0008:
            ci_match += 1
        madd_r = med(d18[k]["pm"]["madd"]) / med(d18[k]["mont"]["madd"])
        dbl_r = med(d18[k]["pm"]["dbl"]) / med(d18[k]["mont"]["dbl"])
        assert abs(madd_r - pub_madd[str(k)]) < 1e-3 and abs(dbl_r - pub_dbl[str(k)]) < 1e-3
        se = (math.log(hi) - math.log(lo)) / (2 * 1.959963984540054)
        pts.append({"k": k, "n": n, "a": a, "src": "S-02594", "ratio": ratio, "lo": lo, "hi": hi, "ci_kind": "95% bootstrap (this verifier, B=2000)",
                    "log_ratio": math.log(ratio), "se": se, "madd_ratio": madd_r, "dbl_ratio": dbl_r})
    pts.sort(key=lambda x: x["k"])
    n_pts = len(pts)
    ks = [p["k"] for p in pts]; ns = [p["n"] for p in pts]; aas = [p["a"] for p in pts]
    y = [p["log_ratio"] for p in pts]; ses = [p["se"] for p in pts]; ws = [1.0 / (s * s) for s in ses]
    # ---- models
    models = {}
    def add_model(name, cols):
        X = [[1.0] + list(c) for c in zip(*cols)] if cols else [[1.0] for _ in pts]
        beta, se, sse, resid = ols(X, y)
        ac, bic = aicc_bic(sse, n_pts, len(beta))
        bw, sew, ssew, residw = ols(X, y, ws)
        models[name] = {"params": len(beta), "beta": beta, "se": se, "rmse": rmse(resid), "sse": sse,
                        "aicc": ac, "bic": bic, "wls_beta": bw, "wls_se": sew, "wls_chi2": ssew, "resid": resid, "wls_resid": residw}
    add_model("H1_step", [[1.0 if n >= 3 else 0.0 for n in ns]])
    add_model("H2_linear_k", [[float(k) for k in ks]])
    add_model("H2_linear_logk", [[math.log(k) for k in ks]])
    add_model("H2_limb_linear", [[float(n - 2) for n in ns]])
    add_model("H3_sparse_a", [[float(a) for a in aas]])
    add_model("H1_plus_a", [[1.0 if n >= 3 else 0.0 for n in ns], [float(a) for a in aas]])
    add_model("H1_plus_k", [[1.0 if n >= 3 else 0.0 for n in ns], [float(k) for k in ks]])
    # within-limb stats
    within = {}
    for n in (2, 3, 4):
        ys = [p["log_ratio"] for p in pts if p["n"] == n]
        as_ = [p["a"] for p in pts if p["n"] == n]
        sd = statistics.stdev(ys) if len(ys) > 1 else None
        within[str(n)] = {"k_list": [p["k"] for p in pts if p["n"] == n], "count": len(ys), "log_ratio_mean": sum(ys) / len(ys),
                          "log_ratio_sd": sd, "log_ratio_range": max(ys) - min(ys), "a_list": as_,
                          "corr_logratio_a": pearson(ys, as_) if len(ys) > 2 else None}
    l2 = [p["log_ratio"] for p in pts if p["n"] == 2]; l34 = [p["log_ratio"] for p in pts if p["n"] >= 3]
    jump_ols = sum(l34) / len(l34) - sum(l2) / len(l2)
    # boundary jump bootstrap: S-02586 points ~ Normal(log_ratio, se); S-02594 points from repeat bootstrap draws
    rngj = random.Random(SEED + 1)
    l2pts = [p for p in pts if p["n"] == 2]; l34pts = [p for p in pts if p["n"] >= 3]
    jb = []
    for _ in range(4000):
        m2 = sum(rngj.gauss(p["log_ratio"], p["se"]) for p in l2pts) / len(l2pts)
        m3 = sum(rngj.choice(boot_log[p["k"]]) for p in l34pts) / len(l34pts)
        jb.append(m3 - m2)
    jb.sort()
    jump_ci = [pct(jb, 0.025), pct(jb, 0.975)]
    # sparse-exp within-limb slope test: correlate a with residual of H1
    h1_resid = models["H1_step"]["resid"]
    r_a_resid = pearson(aas, h1_resid)
    # ---- Jacobian vs mul ratios
    jac2 = []
    for p in pts:
        if p["src"] == "S-02586":
            k = p["k"]
            p["madd_ratio"] = cells[k]["pm"]["jac_madd_cyc"] / cells[k]["mont"]["jac_madd_cyc"]
            p["dbl_ratio"] = cells[k]["pm"]["jac_dbl_cyc"] / cells[k]["mont"]["jac_dbl_cyc"]
            jac2.append(p)
    all_mul = [p["ratio"] for p in pts]; all_madd = [p["madd_ratio"] for p in pts]; all_dbl = [p["dbl_ratio"] for p in pts]
    mul234 = [p["ratio"] for p in pts if p["n"] >= 3]; madd234 = [p["madd_ratio"] for p in pts if p["n"] >= 3]; dbl234 = [p["dbl_ratio"] for p in pts if p["n"] >= 3]
    mul2 = [p["ratio"] for p in jac2]; madd2 = [p["madd_ratio"] for p in jac2]; dbl2 = [p["dbl_ratio"] for p in jac2]
    def linfit(x, yy):
        b, se, sse, res = ols([[1.0, v] for v in x], yy)
        return {"slope": b[1], "intercept": b[0], "slope_se": se[1], "r": pearson(x, yy), "r2": 1 - sse / sum((v - sum(yy) / len(yy)) ** 2 for v in yy), "rmse": rmse(res)}
    jac = {"all12": {"madd_vs_mul": linfit(all_mul, all_madd), "dbl_vs_mul": linfit(all_mul, all_dbl),
                     "spearman_madd": spearman(all_mul, all_madd), "spearman_dbl": spearman(all_mul, all_dbl),
                     "mean_madd_minus_mul": sum(a - b for a, b in zip(all_madd, all_mul)) / n_pts},
           "S02594_3_4limb": {"madd_vs_mul": linfit(mul234, madd234), "dbl_vs_mul": linfit(mul234, dbl234),
                              "spearman_madd": spearman(mul234, madd234), "spearman_dbl": spearman(mul234, dbl234)},
           "S02586_2limb": {"madd_vs_mul": linfit(mul2, madd2), "dbl_vs_mul": linfit(mul2, dbl2),
                            "spearman_madd": spearman(mul2, madd2), "spearman_dbl": spearman(mul2, dbl2)}}
    ranking = sorted(models.items(), key=lambda kv: kv[1]["aicc"])
    out = {"ok": True, "provenance": {"S-02586": "rows2012.json (T-2012)", "S-02594": "rows_t2018.zlib.b64 + params_t2018.json (T-2018)"},
           "reproduction": {"points_2limb": 7, "points_3_4limb": 5, "rows_3_4limb_decoded": REPS * len(KS234) * len(LIBS) * len(METRICS),
                            "max_rel_diff_2limb_ratio_vs_shipped": max_rel_12, "max_rel_diff_3_4limb_ratio_vs_shipped": max_rel_18,
                            "ci95_reproduced_within_8e-4": ci_match},
           "points": pts, "within_limb": within,
           "boundary_jump": {"ols_log": jump_ols, "bootstrap_ci95": jump_ci,
                             "mean_log_2limb": sum(l2) / len(l2), "mean_log_3_4limb": sum(l34) / len(l34),
                             "wls_step_beta": models["H1_step"]["wls_beta"][1], "wls_step_se": models["H1_step"]["wls_se"][1]},
           "models": {k: {kk: vv for kk, vv in v.items() if kk not in ("resid",)} for k, v in models.items()},
           "model_ranking_by_aicc": [k for k, _ in ranking],
           "residual_sparse_a_corr_after_H1": r_a_resid,
           "jacobian_vs_mul": jac,
           "verdict": "see report: H1 boundary step vs H2 smooth trends vs H3 sparse exponent judged by RMSE, AICc/BIC and jumps"}
    print(json.dumps(out, indent=1))
    best = ranking[0][0]
    compact = {"ok": True, "rows_2018_decoded": out["reproduction"]["rows_3_4limb_decoded"], "points": n_pts,
               "ratio_reproduced_all": max_rel_12 < 1e-3 and max_rel_18 < 1e-3, "ci95_reproduced": ci_match,
               "boundary_jump_log": round(jump_ols, 4), "boundary_jump_ci": [round(jump_ci[0], 4), round(jump_ci[1], 4)],
               "within_n2_sd": round(within["2"]["log_ratio_sd"], 4), "within_n3_sd": round(within["3"]["log_ratio_sd"], 4),
               "rmse_H1": round(models["H1_step"]["rmse"], 4), "rmse_H2k": round(models["H2_linear_k"]["rmse"], 4),
               "rmse_H2logk": round(models["H2_linear_logk"]["rmse"], 4), "rmse_H3a": round(models["H3_sparse_a"]["rmse"], 4),
               "aicc_H1": round(models["H1_step"]["aicc"], 2), "aicc_H2k": round(models["H2_linear_k"]["aicc"], 2),
               "aicc_H2logk": round(models["H2_linear_logk"]["aicc"], 2), "aicc_H3a": round(models["H3_sparse_a"]["aicc"], 2),
               "best_aicc": best, "corr_madd_mul_all12": round(jac["all12"]["madd_vs_mul"]["r"], 4),
               "slope_madd_mul_all12": round(jac["all12"]["madd_vs_mul"]["slope"], 4),
               "resid_a_corr": round(r_a_resid, 4)}
    line = "ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"))
    assert len(line) < 6000
    print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
