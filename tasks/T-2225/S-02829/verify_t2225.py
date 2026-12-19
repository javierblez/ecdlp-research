#!/usr/bin/env python3
"""T-2225 stdlib data-only verifier/analyzer (no peer code executed).
Decodes rows_dataonly_2225.lzma.b85 (six shipped G6 packs, 8,700 rows), reproduces
deep classes prod>32e6 and detP histograms, prior within-J P-vs-prod slope/AUC,
fits log(prod)-log(J)*Pgroup models (pack FE and pack+J FE, separate groups),
reports interaction/slopes/CIs/residual diagnostics/leave-one-pack-out stability,
tests P-distribution shift with J (chi-square, Wilson CIs, per-J period medians),
and applies the pre-registered >=0.15 interaction hypothesis verdict.
Prints compact JSON (<6 KB) and writes results_t2225.json."""
import base64, collections, json, lzma, math, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
PACKS = ["T-2147", "T-2159", "T-2164", "T-2187", "T-2196", "T-2186"]
DEEP = 32_000_000


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def median(v): return pct(v, 0.5)
def r4(x): return None if x is None else round(x, 4)
def r6(x): return None if x is None else round(x, 6)


def gammaincc(a, x):
    """Regularized upper incomplete gamma Q(a,x), stdlib series/continued fraction."""
    if x <= 0: return 1.0
    if x < a + 1.0:
        ap = a; summ = 1.0 / a; delt = summ
        for _ in range(1000):
            ap += 1.0; delt *= x / ap; summ += delt
            if abs(delt) < abs(summ) * 1e-14: break
        P = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - P))
    b = x + 1.0 - a; c = 1e300; d = 1.0 / b; h = d
    for i in range(1, 1000):
        an = -i * (i - a); b += 2.0
        d = an * d + b
        if abs(d) < 1e-300: d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300: c = 1e-300
        d = 1.0 / d; delt = d * c; h *= delt
        if abs(delt - 1.0) < 1e-14: break
    return math.exp(-x + a * math.log(x) - math.lgamma(a)) * h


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
        d = 1.0 / d; delt = d * c; h *= delt
        if abs(delt - 1.0) < EPS: break
    return h


def betai(a, b, x):
    if x <= 0.0: return 0.0
    if x >= 1.0: return 1.0
    bt = math.exp(math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * betacf(a, b, x) / a
    return 1.0 - bt * betacf(b, a, 1.0 - x) / b


def f1_survival(F, df2):
    """P(F_{1,df2} >= F) = I_{df2/(df2+F)}(df2/2, 1/2)."""
    if F <= 0: return 1.0
    return betai(df2 / 2.0, 0.5, df2 / (df2 + F))


def invert(A):
    n = len(A)
    aug = [A[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-12: raise ValueError("singular")
        if piv != col: aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if f:
                    rowr = aug[r]; rowc = aug[col]
                    for j in range(2 * n): rowr[j] -= f * rowc[j]
    return [row[n:] for row in aug]


def diagnostics(res, rss, r2, rmse, aic):
    n = len(res); mean = sum(res) / n
    sd = math.sqrt(sum((x - mean) ** 2 for x in res) / n)
    skew = (sum((x - mean) ** 3 for x in res) / n) / (sd ** 3) if sd > 0 else 0.0
    kurt = (sum((x - mean) ** 4 for x in res) / n) / (sd ** 4) - 3.0 if sd > 0 else 0.0
    return {"n": n, "rss": r4(rss), "r2": r6(r2), "rmse": r6(rmse), "aic": r4(aic),
            "resid_mean": r6(mean), "resid_sd": r6(sd), "resid_min": r4(min(res)),
            "resid_q025": r4(pct(res, 0.025)), "resid_median": r4(pct(res, 0.5)),
            "resid_q975": r4(pct(res, 0.975)), "resid_max": r4(max(res)),
            "resid_maxabs": r4(max(abs(x) for x in res)), "resid_skew": r4(skew), "resid_excess_kurtosis": r4(kurt)}


def ols(X, y):
    n = len(y); p = len(X[0])
    XtX = [[sum(X[k][i] * X[k][j] for k in range(n)) for j in range(p)] for i in range(p)]
    Xty = [sum(X[k][i] * y[k] for k in range(n)) for i in range(p)]
    inv = invert(XtX)
    beta = [sum(inv[i][j] * Xty[j] for j in range(p)) for i in range(p)]
    yhat = [sum(X[k][j] * beta[j] for j in range(p)) for k in range(n)]
    res = [y[k] - yhat[k] for k in range(n)]
    rss = sum(x * x for x in res); dof = n - p; s2 = rss / dof
    C = [[s2 * inv[i][j] for j in range(p)] for i in range(p)]
    my = sum(y) / n; tss = sum((v - my) ** 2 for v in y); r2 = 1.0 - rss / tss
    rmse = math.sqrt(rss / n); aic = n * math.log(rss / n) + 2 * p
    return {"beta": beta, "C": C, "p": p, "rss": rss, "dof": dof, "diag": diagnostics(res, rss, r2, rmse, aic), "res": res}


def se(C, i): return math.sqrt(max(0.0, C[i][i]))


def add_pack_dummies(row, pack, packs, start=None):
    ref = packs[0]
    row += [1.0 if pack == p else 0.0 for p in packs[1:]]
    return row


def design_packFE(rows, interaction=True):
    packs = sorted(set(r["pack"] for r in rows), key=lambda p: PACKS.index(p))
    X = []; y = []
    for r in rows:
        row = [1.0, r["x"], float(r["G"])]
        if interaction: row.append(r["x"] * r["G"])
        add_pack_dummies(row, r["pack"], packs)
        X.append(row); y.append(r["y"])
    names = ["const", "x", "G"] + (["xG"] if interaction else []) + ["pack_" + p for p in packs[1:]]
    return X, y, names


def design_packJFE(rows, interaction=True):
    packs = sorted(set(r["pack"] for r in rows), key=lambda p: PACKS.index(p))
    js = sorted(set(r["J"] for r in rows))
    X = []; y = []
    for r in rows:
        row = [1.0, float(r["G"])]
        if interaction: row.append(r["x"] * r["G"])
        add_pack_dummies(row, r["pack"], packs)
        row += [1.0 if r["J"] == j else 0.0 for j in js[1:]]
        X.append(row); y.append(r["y"])
    names = ["const", "G"] + (["xG"] if interaction else []) + ["pack_" + p for p in packs[1:]] + ["J_" + str(j) for j in js[1:]]
    return X, y, names


def prior_wslope(rows):
    num = den = 0.0
    byJ = collections.defaultdict(list)
    for r in rows: byJ[r["J"]].append(r)
    for J, grp in byJ.items():
        mx = sum(r["P"] for r in grp) / len(grp)
        my = sum(math.log2(r["prod"]) for r in grp) / len(grp)
        for r in grp:
            num += (r["P"] - mx) * (math.log2(r["prod"]) - my)
            den += (r["P"] - mx) ** 2
    return num / den if den else None


def auc_lower(rows):
    p6 = [r["prod"] for r in rows if r["G"] == 0]
    p7 = [r["prod"] for r in rows if r["G"] == 1]
    if not p6 or not p7: return None
    win = sum(1 for a in p7 for b in p6 if a < b) + 0.5 * sum(1 for a in p7 for b in p6 if a == b)
    return win / (len(p7) * len(p6))


def wilson(k, n):
    if n <= 0: return [None, None]
    z = 1.959963984540054; p = k / n; den = 1 + z * z / n
    cen = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [r4(max(0.0, cen - half)), r4(min(1.0, cen + half))]


def main():
    prov = json.load(open(os.path.join(HERE, "provenance_t2225.json"), encoding="ascii"))
    assert prov["task"] == "T-2225" and prov["rows"] == 8700 and prov["magic"] == "T2225DO1"
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2225.lzma.b85"), "rb").read()))
    mg, nr = struct.unpack_from("<8sQ", raw, 0); assert mg == b"T2225DO1" and nr == 8700
    rows = []; pos = 16
    for _ in range(8700):
        J, l16, det, code = struct.unpack_from("<HIBB", raw, pos); pos += 8
        assert 0 <= code < len(PACKS)
        prod = J * l16
        rows.append({"pack": PACKS[code], "J": J, "l16": l16, "P": det, "prod": prod,
                     "G": 1 if det >= 7 else 0, "deep": prod > DEEP,
                     "x": math.log(J), "y": math.log(prod) if prod > 0 else None})
    assert pos == len(raw)
    deep = [r for r in rows if r["deep"]]
    assert len(rows) == 8700 and len(deep) == 850 and sum(r["G"] for r in deep) == 149
    P_hist = dict(sorted(collections.Counter(r["P"] for r in deep).items()))
    P_byJ = {str(J): dict(sorted(collections.Counter(r["P"] for r in deep if r["J"] == J).items())) for J in sorted(set(r["J"] for r in deep))}
    deep_by_pack = {p: sum(1 for r in deep if r["pack"] == p) for p in PACKS}
    # C1 prior consistency
    t2187 = [r for r in deep if r["pack"] == "T-2187"]
    prev2187 = {"n": len(t2187), "withinJ_centered_slope_log2prod_on_P": r4(prior_wslope(t2187)),
                "auc_Pge7_vs_P6_lower_prod": r4(auc_lower(t2187)), "P_ge7": sum(r["G"] for r in t2187)}
    assert prev2187["withinJ_centered_slope_log2prod_on_P"] == -0.0069 and prev2187["auc_Pge7_vs_P6_lower_prod"] == 0.7599
    pooled_prior = {"n": len(deep), "withinJ_centered_slope_log2prod_on_P": r4(prior_wslope(deep)),
                    "auc_Pge7_vs_P6_lower_prod": r4(auc_lower(deep)), "P_ge7": sum(r["G"] for r in deep)}
    # C2 models
    X, y, names = design_packFE(deep, True); m1 = ols(X, y)
    ix = names.index("x"); ixg = names.index("xG")
    b6 = m1["beta"][ix]; b7 = m1["beta"][ix] + m1["beta"][ixg]; d = m1["beta"][ixg]
    se6 = se(m1["C"], ix); se7 = math.sqrt(max(0.0, m1["C"][ix][ix] + m1["C"][ixg][ixg] + 2 * m1["C"][ix][ixg]))
    dse = se(m1["C"], ixg)
    slopes_pack = {"b_P6": r4(b6), "b_P6_ci": [r4(b6 - 1.96 * se6), r4(b6 + 1.96 * se6)],
                   "b_Pge7": r4(b7), "b_Pge7_ci": [r4(b7 - 1.96 * se7), r4(b7 + 1.96 * se7)],
                   "interaction_d": r4(d), "interaction_ci": [r4(d - 1.96 * dse), r4(d + 1.96 * dse)]}
    Xh, yh, names_h = design_packFE(deep, False); mh = ols(Xh, yh)
    F = ((mh["rss"] - m1["rss"]) / 1.0) / (m1["rss"] / m1["dof"]); pF = f1_survival(F, m1["dof"])
    # pack + J FE interaction
    X2, y2, names2 = design_packJFE(deep, True); m2 = ols(X2, y2); jixg = names2.index("xG")
    d2 = m2["beta"][jixg]; d2se = se(m2["C"], jixg)
    X2h, y2h, _ = design_packJFE(deep, False); m2h = ols(X2h, y2h)
    F2 = ((m2h["rss"] - m2["rss"]) / 1.0) / (m2["rss"] / m2["dof"]); pF2 = f1_survival(F2, m2["dof"])
    jfe = {"interaction_d": r4(d2), "interaction_ci": [r4(d2 - 1.96 * d2se), r4(d2 + 1.96 * d2se)],
           "F_homogeneous_vs_interaction": r4(F2), "p_F": float("%.4g" % pF2), "diag": m2["diag"]}
    # separate slopes per P group
    sep = {}
    for g, lab in [(0, "P6"), (1, "Pge7")]:
        sub = [r for r in deep if r["G"] == g]
        packs = sorted(set(r["pack"] for r in sub), key=lambda p: PACKS.index(p))
        Xs = []; ys = []
        for r in sub:
            row = [1.0, r["x"]]; add_pack_dummies(row, r["pack"], packs); Xs.append(row); ys.append(r["y"])
        ms = ols(Xs, ys); bs = ms["beta"][1]; ses = se(ms["C"], 1)
        sep[lab] = {"n": len(sub), "slope": r4(bs), "ci": [r4(bs - 1.96 * ses), r4(bs + 1.96 * ses)], "rmse": ms["diag"]["rmse"], "r2": ms["diag"]["r2"]}
    # leave-one-pack-out packFE interaction
    lopo = {}
    for drop in PACKS:
        sub = [r for r in deep if r["pack"] != drop]
        Xl, yl, nl = design_packFE(sub, True); ml = ols(Xl, yl); il = nl.index("xG")
        lopo[drop] = {"n": len(sub), "interaction_d": r4(ml["beta"][il]),
                      "ci": [r4(ml["beta"][il] - 1.96 * se(ml["C"], il)), r4(ml["beta"][il] + 1.96 * se(ml["C"], il))],
                      "b_P6": r4(ml["beta"][1]), "b_Pge7": r4(ml["beta"][1] + ml["beta"][il])}
    # J subsets
    sub_tbl = {}
    for lab, sel in [("J8_J16", lambda r: r["J"] <= 16), ("Jge32", lambda r: r["J"] >= 32)]:
        sub = [r for r in deep if sel(r)]
        Xs, ys, ns = design_packFE(sub, True); ms = ols(Xs, ys); isg = ns.index("xG")
        sub_tbl[lab] = {"n": len(sub), "G1": sum(r["G"] for r in sub), "interaction_d": r4(ms["beta"][isg]),
                        "ci": [r4(ms["beta"][isg] - 1.96 * se(ms["C"], isg)), r4(ms["beta"][isg] + 1.96 * se(ms["C"], isg))],
                        "b_P6": r4(ms["beta"][1]), "b_Pge7": r4(ms["beta"][1] + ms["beta"][isg])}
    # C3 P distribution shift with J
    js = sorted(set(r["J"] for r in deep))
    obs = []
    for J in js:
        rs = [r for r in deep if r["J"] == J]; g = sum(r["G"] for r in rs); obs.append((g, len(rs) - g))
    tot7 = sum(a for a, b in obs); tot6 = sum(b for a, b in obs); tot = tot7 + tot6
    chi2 = 0.0
    for g, n6 in obs:
        n = g + n6; e7 = tot7 * n / tot; e6 = tot6 * n / tot
        chi2 += (g - e7) ** 2 / e7 + (n6 - e6) ** 2 / e6
    df = len(js) - 1; pchi = gammaincc(df / 2.0, chi2 / 2.0)
    # full period-category chi2 (P6,P7,P8,P9+)
    cats = ["6", "7", "8", "9plus"]
    cat_idx = lambda p: 0 if p == 6 else (1 if p == 7 else (2 if p == 8 else 3))
    tab = [[0] * 4 for _ in js]
    for r in deep:
        tab[js.index(r["J"])][cat_idx(r["P"])] += 1
    rowtot = [sum(row) for row in tab]; coltot = [sum(tab[i][j] for i in range(len(js))) for j in range(4)]
    chi2_full = 0.0
    for i in range(len(js)):
        for j in range(4):
            e = rowtot[i] * coltot[j] / tot
            if e > 0: chi2_full += (tab[i][j] - e) ** 2 / e
    df_full = (len(js) - 1) * (4 - 1); pfull = gammaincc(df_full / 2.0, chi2_full / 2.0)
    perJ = {}
    for J, (g, n6) in zip(js, obs):
        n = g + n6
        med6 = median([r["prod"] for r in deep if r["J"] == J and r["G"] == 0])
        med7 = median([r["prod"] for r in deep if r["J"] == J and r["G"] == 1])
        perJ[str(J)] = {"n": n, "P6": n6, "P_ge7": g, "frac_P_ge7": r4(g / n), "wilson_ci": wilson(g, n),
                        "median_prod_P6": r4(med6), "median_prod_Pge7": r4(med7),
                        "median_ratio_Pge7_over_P6": r4(med7 / med6) if (med6 and med7) else None,
                        "P_hist": P_byJ[str(J)]}
    # pre-registered verdict
    ci = slopes_pack["interaction_ci"]
    ci_excl = (ci[0] > 0 or ci[1] < 0)
    mag_ok = abs(d) >= 0.15
    p_shift_ok = pchi < 0.05
    support = bool(mag_ok and ci_excl and p_shift_ok)
    refute = bool((not ci_excl) and pF >= 0.05)
    outcome = "completed" if support else ("negative" if refute else "inconclusive")
    summary = {
        "ok": True, "task": "T-2225", "rows_all": 8700, "deep": 850, "P_ge7": 149,
        "deep_by_pack": deep_by_pack, "P_hist": P_hist,
        "prior_consistency": {"T2187_subset": prev2187, "all_six_packs": pooled_prior},
        "packFE": slopes_pack, "packFE_diag": m1["diag"], "homog_F": r4(F), "homog_p": float("%.4g" % pF),
        "packJFE": jfe, "separate": sep, "leave_one_pack_out": lopo, "J_subsets": sub_tbl,
        "P_shift": {"chi2_Pge7_vs_P6": r4(chi2), "df": df, "p": float("%.4g" % pchi),
                    "cramers_v": r4(math.sqrt(chi2 / tot)), "full_period_chi2": r4(chi2_full), "df_full": df_full,
                    "p_full": float("%.4g" % pfull), "byJ": perJ},
        "hypothesis_check": {"abs_interaction_ge_0.15": mag_ok, "interaction_CI_excludes_0": ci_excl,
                             "P_shift_p_lt_0.05": p_shift_ok, "support_conditions_met": support,
                             "refutation_conditions_met": refute, "outcome": outcome},
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {"task": "T-2225", "dataonly": True, "provenance": prov, "deep_period_hist": P_hist,
            "prior_consistency": summary["prior_consistency"], "models": {
                "packFE": {"coefficients": [r4(x) for x in m1["beta"]], "names": names, "diagnostics": m1["diag"],
                           "slopes": slopes_pack, "homog_F": F, "homog_p": pF},
                "packJFE": {"coefficients": [r4(x) for x in m2["beta"]], "names": names2, "diagnostics": m2["diag"], **jfe},
                "separate": sep, "leave_one_pack_out": lopo, "J_subsets": sub_tbl},
            "P_shift": summary["P_shift"], "byJ_all_deep": perJ,
            "verdict": {"outcome": outcome, "support": support, "refute": refute,
                        "rule": "supports if |interaction|>=0.15 with CI excluding 0 and P distribution shifts with J; refuted if interaction CI includes 0 and homogeneous slope fits within residual noise (F p>=0.05)"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2225.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
