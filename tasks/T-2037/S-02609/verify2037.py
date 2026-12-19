# T-2037 stdlib verifier. Reads inputs2037.tsv and rows2037.csv from its own
# directory; validates the fresh scalar-class G6 reimplementation against all
# 118 S-02599 start0 checkpoints, then recomputes AUCs, cluster-bootstrap CIs,
# late-window hazard ratios, gap-cluster exceedance, threshold confusion and
# period-augmented AUC from the shipped rows.
import collections
import csv
import json
import math
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
BOOT_SEED = 20261219
B_AUC = 2000
B_DELTA = 1000
BS = [64, 128, 256]


def load():
    inp = list(csv.DictReader(open(os.path.join(HERE, "inputs2037.tsv"), encoding="ascii")))
    rows = list(csv.DictReader(open(os.path.join(HERE, "rows2037.csv"), encoding="ascii")))
    for r in rows:
        for k in list(r.keys()):
            if k in ("idx", "seed", "curve", "J", "table"):
                r[k] = int(r[k])
            elif k in ("label", "group"):
                pass
            else:
                r[k] = float(r[k]) if ("." in r[k] or "e" in r[k].lower()) else int(r[k])
    return inp, rows


def enrich(rows):
    for r in rows:
        lw = [r["lag2_w%d" % i] for i in range(16)]
        ew = [r["esc_w%d" % i] for i in range(16)]
        r["lag2_w"] = lw
        r["esc_w"] = ew
        r["h_w"] = [x / 1e6 for x in lw]
        r["h_mid"] = (r["lag2_8m"] - r["lag2_4m"]) / 4e6
        r["h_late"] = (r["lag2_16m"] - r["lag2_8m"]) / 8e6
        r["q_mid"] = (r["lag2_8m"] - r["lag2_4m"]) / max(1, r["esc_8m"] - r["esc_4m"])
        r["q_late"] = (r["lag2_16m"] - r["lag2_8m"]) / max(1, r["esc_16m"] - r["esc_8m"])
        r["period_flag"] = 1 if r["detP_any"] > 0 else 0
        a = r["a_eff_16m"]
        r["outcome"] = "deep" if a < 0.5 else ("persistent_mild" if a < 5.0 else "clean")


def check(inp, rows):
    assert len(inp) == 118
    groups = collections.Counter(r["group"] for r in inp)
    assert groups == {"persistent_mild": 56, "clean": 59, "mild_clean": 3}, groups
    assert len(rows) == 236
    assert collections.Counter(r["seed"] for r in rows) == {0: 118, 1: 118}
    inp_by = {int(r["idx"]): r for r in inp}
    mism = 0
    checks = 0
    for r in rows:
        base = inp_by[r["idx"]]
        assert r["r"] == int(base["r"]) and r["lam"] == int(base["lam"])
        assert r["curve"] == int(base["curve"]) and r["J"] == int(base["J"]) and r["table"] == int(base["table"])
        assert r["group"] == base["group"] and r["label"] == base["label"]
        assert abs(r["a_eff_16m"] - 16e6 / (r["J"] * r["lag2_16m"])) < 1e-4
        assert abs(r["a_eff_8m"] - 8e6 / (r["J"] * r["lag2_8m"])) < 1e-4
        assert abs(r["a_eff_4m"] - 4e6 / (r["J"] * r["lag2_4m"])) < 1e-4
        l2 = [r["lag2_w%d" % i] for i in range(16)]
        ew = [r["esc_w%d" % i] for i in range(16)]
        assert all(x >= 0 for x in l2 + ew)
        assert sum(l2) == r["lag2_16m"] and sum(ew) == r["esc_16m"]
        assert sum(l2[:4]) == r["lag2_4m"] and sum(ew[:4]) == r["esc_4m"]
        assert sum(l2[:8]) == r["lag2_8m"] and sum(ew[:8]) == r["esc_8m"]
        assert all(l2[i] <= ew[i] for i in range(16))
        qs = [r["g_min"], r["g_p10"], r["g_p25"], r["g_p50"], r["g_p75"], r["g_p90"], r["g_p95"], r["g_p99"], r["g_max"]]
        assert all(qs[i] <= qs[i + 1] for i in range(len(qs) - 1)) and r["g_mean"] > 0
        assert r["g_short_count"] <= r["esc_16m"] - 1 and r["g_cluster_max_J"] <= r["g_short_count"]
        assert 0 <= r["detP_le12"] <= 12 and (r["detP_13_64"] == 0 or 13 <= r["detP_13_64"] <= 64)
        assert r["detP_any"] == (r["detP_le12"] or r["detP_13_64"] or 0)
        if r["detP_any"] > 0:
            assert r["detS_any"] > 0
        if r["seed"] == 0:
            for f in ("lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"):
                checks += 1
                if r[f] != int(base["shipped_" + f]):
                    mism += 1
    assert mism == 0
    return mism, checks


def auc_pairs(pairs):
    pairs = [(s, y) for s, y in pairs if y is not None]
    n1 = sum(y for _, y in pairs)
    n0 = len(pairs) - n1
    if n1 == 0 or n0 == 0:
        return None
    pairs.sort(key=lambda x: x[0])
    n = len(pairs)
    ranksum = 0.0
    i = 0
    while i < n:
        j = i
        while j < n and pairs[j][0] == pairs[i][0]:
            j += 1
        avg = (i + j - 1) / 2.0 + 1.0
        for k in range(i, j):
            if pairs[k][1] == 1:
                ranksum += avg
        i = j
    return (ranksum - n1 * (n1 + 1) / 2.0) / (n1 * n0)


def lf_fixed(r):
    if r["group"] == "persistent_mild":
        return 1
    if r["group"] == "clean":
        return 0
    return None


def lf_outcome(r):
    if r["outcome"] == "persistent_mild":
        return 1
    if r["outcome"] == "clean":
        return 0
    return None


def boot_ci(data, statfn, cluster_key, B):
    rng = random.Random(BOOT_SEED)
    clusters = sorted({r[cluster_key] for r in data})
    groups = {c: [r for r in data if r[cluster_key] == c] for c in clusters}
    vals = []
    for _ in range(B):
        samp = []
        for _ in range(len(clusters)):
            samp.extend(groups[rng.choice(clusters)])
        v = statfn(samp)
        if v is not None and math.isfinite(v):
            vals.append(v)
    vals.sort()
    n = len(vals)
    assert n >= B // 2, (len(vals), B)
    return [vals[int(0.025 * n)], vals[int(0.975 * n)]]


def auc_for(data, lf, key="h_mid"):
    return auc_pairs([(r[key], lf(r)) for r in data if lf(r) is not None])


def hr_stat(samp, lf, key="h_late"):
    pos = [r[key] for r in samp if lf(r) == 1]
    neg = [r[key] for r in samp if lf(r) == 0]
    if not pos or not neg:
        return None
    m0 = sum(neg) / len(neg)
    return (sum(pos) / len(pos)) / m0 if m0 > 0 else None


def pct95(vals):
    s = sorted(vals)
    return s[math.ceil(0.95 * len(s)) - 1]


def fit_logit(data, featfn, lf, ridge=1e-6):
    xs = [(featfn(r), lf(r)) for r in data if lf(r) is not None]
    p = len(xs[0][0])
    beta = [0.0] * p
    it = 0
    for it in range(100):
        g = [0.0] * p
        H = [[0.0] * p for _ in range(p)]
        for x, y in xs:
            eta = sum(beta[i] * x[i] for i in range(p))
            eta = max(-40.0, min(40.0, eta))
            pr = 1.0 / (1.0 + math.exp(-eta))
            w = pr * (1.0 - pr)
            for i in range(p):
                g[i] += x[i] * (y - pr)
                for j in range(p):
                    H[i][j] += w * x[i] * x[j]
        for i in range(p):
            H[i][i] += ridge
        A = [H[i][:] + [g[i]] for i in range(p)]
        for i in range(p):
            piv = max(range(i, p), key=lambda k: abs(A[k][i]))
            A[i], A[piv] = A[piv], A[i]
            if abs(A[i][i]) < 1e-12:
                A[i][i] = 1e-12
            for k in range(i + 1, p):
                f = A[k][i] / A[i][i]
                for j in range(i, p + 1):
                    A[k][j] -= f * A[i][j]
        delta = [0.0] * p
        for i in reversed(range(p)):
            delta[i] = (A[i][p] - sum(A[i][j] * delta[j] for j in range(i + 1, p))) / A[i][i]
        beta = [beta[i] + delta[i] for i in range(p)]
        if max(abs(d) for d in delta) < 1e-9:
            break
    return beta, it + 1


def main():
    inp, rows = load()
    enrich(rows)
    mism, checks = check(inp, rows)
    byseed = {s: [r for r in rows if r["seed"] == s and r["group"] in ("persistent_mild", "clean")] for s in (0, 1)}
    res = {"task": "T-2037", "rows": len(rows), "start0_mismatches": mism, "start0_checks": checks}

    # Primary score h_mid = 4M..8M lag-2 escapes per addition (mean window rate).
    auc_fixed = {s: auc_for(byseed[s], lf_fixed) for s in (0, 1)}
    auc_outcome = {s: auc_for(byseed[s], lf_outcome) for s in (0, 1)}
    ci = {}
    for s in (0, 1):
        for lab, lf in (("fixed", lf_fixed), ("outcome", lf_outcome)):
            fn = lambda samp, lf=lf: auc_for(samp, lf)
            ci[(s, lab, "table")] = boot_ci(byseed[s], fn, "table", B_AUC)
            ci[(s, lab, "curve")] = boot_ci(byseed[s], fn, "curve", B_AUC)
            vals = ci[(s, lab, "table")] + ci[(s, lab, "curve")]
    print("AUC h_mid start0 fixed/outcome = %.4f / %.4f (n=115 pos=%d) tableCI=[%.4f,%.4f] curveCI=[%.4f,%.4f]" % (
        auc_fixed[0], auc_outcome[0], sum(1 for r in byseed[0] if lf_fixed(r) == 1),
        *ci[(0, "fixed", "table")], *ci[(0, "fixed", "curve")]))
    print("AUC h_mid heldout salt fixed 56/59 = %.4f tableCI=[%.4f,%.4f] curveCI=[%.4f,%.4f]" % (
        auc_fixed[1], *ci[(1, "fixed", "table")], *ci[(1, "fixed", "curve")]))
    print("AUC h_mid heldout salt outcome-defined n=%d pos=%d = %.4f tableCI=[%.4f,%.4f] curveCI=[%.4f,%.4f]" % (
        sum(1 for r in byseed[1] if lf_outcome(r) is not None),
        sum(1 for r in byseed[1] if lf_outcome(r) == 1), auc_outcome[1],
        *ci[(1, "outcome", "table")], *ci[(1, "outcome", "curve")]))
    # Conditional lag-2 share q_mid secondary score.
    q_fixed = {s: auc_for(byseed[s], lf_fixed, "q_mid") for s in (0, 1)}
    q_out = {s: auc_for(byseed[s], lf_outcome, "q_mid") for s in (0, 1)}
    print("AUC q_mid start0=%.4f salt_fixed=%.4f salt_outcome=%.4f" % (q_fixed[0], q_fixed[1], q_out[1]))
    res["auc"] = {
        "start0_fixed": round(auc_fixed[0], 4),
        "heldout_fixed_56_59": round(auc_fixed[1], 4),
        "heldout_fixed_ci_table": [round(x, 4) for x in ci[(1, "fixed", "table")]],
        "heldout_fixed_ci_curve": [round(x, 4) for x in ci[(1, "fixed", "curve")]],
        "heldout_outcome": round(auc_outcome[1], 4),
        "heldout_outcome_ci_table": [round(x, 4) for x in ci[(1, "outcome", "table")]],
        "heldout_outcome_ci_curve": [round(x, 4) for x in ci[(1, "outcome", "curve")]],
        "q_mid_start0": round(q_fixed[0], 4),
        "q_mid_heldout_fixed": round(q_fixed[1], 4),
        "q_mid_heldout_outcome": round(q_out[1], 4),
    }

    # Late-window mean lag-2 hazard ratio (mild mean / clean mean).
    hr = {}
    for name, s, lf in (("start0_fixed", 0, lf_fixed), ("heldout_fixed", 1, lf_fixed), ("heldout_outcome", 1, lf_outcome)):
        point = hr_stat(byseed[s], lf)
        fn = lambda samp, lf=lf: hr_stat(samp, lf)
        tab = boot_ci(byseed[s], fn, "table", B_AUC)
        cur = boot_ci(byseed[s], fn, "curve", B_AUC)
        hr[name] = {"ratio": point, "table": tab, "curve": cur}
        print("HR h_late %s = %.3f tableCI=[%.3f,%.3f] curveCI=[%.3f,%.3f]" % (name, point, *tab, *cur))
    res["hr_late"] = {k: {"ratio": round(v["ratio"], 3), "table": [round(x, 3) for x in v["table"]],
                          "curve": [round(x, 3) for x in v["curve"]]} for k, v in hr.items()}

    # Gap-cluster exceedance: cluster = maximal consecutive run of gaps <= J;
    # clean 95th percentile computed per J on matched clean rows (fixed labels),
    # or clean outcome rows for the outcome-defined sensitivity.
    for name, s, lf in (("seed0_fixed", 0, lf_fixed), ("seed1_fixed", 1, lf_fixed), ("seed1_outcome", 1, lf_outcome)):
        data = [r for r in byseed[s] if lf(r) is not None]
        exc = set()
        per = {}
        for J in BS:
            clean = [r["g_cluster_max_J"] for r in data if r["J"] == J and lf(r) == 0]
            q95 = pct95(clean)
            mild = [r for r in data if r["J"] == J and lf(r) == 1]
            ex = [r for r in mild if r["g_cluster_max_J"] > q95]
            exc.update(r["idx"] for r in ex)
            per[str(J)] = {"cleanQ95": int(q95), "exceed": len(ex), "mild_n": len(mild)}
        tot = sum(1 for r in data if lf(r) == 1)
        res.setdefault("gap_cluster", {})[name] = {"per_J": per, "exceed_distinct": len(exc), "mild_total": tot}
        print("GAP %s: exceed distinct %d/%d (%.1f%%) perJ=%s" % (
            name, len(exc), tot, 100.0 * len(exc) / tot, json.dumps(per, separators=(",", ":"))))

    # Fixed threshold calibrated on start0 only (Youden J on h_mid).
    tr = [(r["h_mid"], lf_fixed(r)) for r in byseed[0] if lf_fixed(r) is not None]
    uniq = sorted({s for s, _ in tr})
    cands = [(uniq[i] + uniq[i + 1]) / 2.0 for i in range(len(uniq) - 1)]

    def youden(t):
        tp = sum(1 for s, y in tr if y == 1 and s >= t)
        fn = sum(1 for s, y in tr if y == 1 and s < t)
        fp = sum(1 for s, y in tr if y == 0 and s >= t)
        tn = sum(1 for s, y in tr if y == 0 and s < t)
        return tp / (tp + fn) - fp / (fp + tn), tp, fn, fp, tn

    thr = max(cands, key=lambda t: (youden(t)[0], -abs(t)))
    print("THRESHOLD start0 h_mid=%.6f youden=%.4f" % (thr, youden(thr)[0]))
    confs = {}
    for name, s, lf in (("start0_fixed", 0, lf_fixed), ("heldout_fixed", 1, lf_fixed), ("heldout_outcome", 1, lf_outcome)):
        tp = fn = fp = tn = 0
        for r in byseed[s]:
            y = lf(r)
            if y is None:
                continue
            pred = 1 if r["h_mid"] >= thr else 0
            if y == 1 and pred == 1: tp += 1
            elif y == 1: fn += 1
            elif pred == 1: fp += 1
            else: tn += 1
        confs[name] = [tp, fn, fp, tn]
        print("CONF %s TP=%d FN=%d FP=%d TN=%d" % (name, tp, fn, fp, tn))
    res["threshold"] = {"value": thr, "confusion_TP_FN_FP_TN": confs}

    # Exact-period features: logistic model on start0 [1, z(h_mid), period_flag].
    train = byseed[0]
    hm = [r["h_mid"] for r in train]
    mu = sum(hm) / len(hm)
    sd = (sum((x - mu) ** 2 for x in hm) / len(hm)) ** 0.5
    feat = lambda r: [1.0, (r["h_mid"] - mu) / sd, float(r["period_flag"])]
    beta, iters = fit_logit(train, feat, lf_fixed)
    for r in rows:
        z = sum(beta[i] * feat(r)[i] for i in range(3))
        r["ext_score"] = 1.0 / (1.0 + math.exp(-max(-40.0, min(40.0, z))))
    ext_auc = {}
    delta_ci = {}
    for name, s, lf in (("start0_fixed", 0, lf_fixed), ("heldout_fixed", 1, lf_fixed), ("heldout_outcome", 1, lf_outcome)):
        base = auc_for(byseed[s], lf, "h_mid")
        ext = auc_for(byseed[s], lf, "ext_score")
        ext_auc[name] = {"base": base, "ext": ext}

        def dstat(samp, lf=lf):
            a = auc_for(samp, lf, "ext_score")
            b = auc_for(samp, lf, "h_mid")
            return None if a is None or b is None else a - b
        tab = boot_ci(byseed[s], dstat, "table", B_DELTA)
        cur = boot_ci(byseed[s], dstat, "curve", B_DELTA)
        delta_ci[name] = {"table": tab, "curve": cur}
        print("PERIOD_EXT %s baseAUC=%.4f extAUC=%.4f deltaCI_table=[%.4f,%.4f] deltaCI_curve=[%.4f,%.4f]" % (
            name, base, ext, *tab, *cur))
    print("LOGIT beta=%s iterations=%d" % ([round(x, 4) for x in beta], iters))
    res["period_extension"] = {
        "logit_beta": [round(x, 6) for x in beta],
        "auc": {k: {"base": round(v["base"], 4), "ext": round(v["ext"], 4)} for k, v in ext_auc.items()},
        "delta": {k: {"table": [round(x, 4) for x in v["table"]], "curve": [round(x, 4) for x in v["curve"]]}
                  for k, v in delta_ci.items()},
    }

    # Sensitivity: shipped rows span 20 certified curves 0..19; restrict to 0..15.
    sub = [r for r in rows if r["curve"] <= 15]
    sens = {}
    for s in (0, 1):
        d = [r for r in sub if r["seed"] == s and r["group"] in ("persistent_mild", "clean")]
        sens["seed%d_fixed" % s] = auc_for(d, lf_fixed)
        sens["seed%d_outcome" % s] = auc_for(d, lf_outcome)
    print("SENS curves0..15 AUC start0=%.4f salt_fixed=%.4f salt_outcome=%.4f" % (
        sens["seed0_fixed"], sens["seed1_fixed"], sens["seed1_outcome"]))
    res["curves0_15_auc"] = {k: round(v, 4) for k, v in sens.items()}

    # Pre-registered verdict: fixed 56 persistent-mild vs 59 matched-clean table labels.
    ci_low_tab = ci[(1, "fixed", "table")][0]
    ci_low_cur = ci[(1, "fixed", "curve")][0]
    ci_hi_tab = ci[(1, "fixed", "table")][1]
    ci_hi_cur = ci[(1, "fixed", "curve")][1]
    auc_ho = auc_fixed[1]
    hr_low = min(hr["heldout_fixed"]["table"][0], hr["heldout_fixed"]["curve"][0])
    includes_07 = (ci_low_tab <= 0.7 <= ci_hi_tab) or (ci_low_cur <= 0.7 <= ci_hi_cur)
    supports = (auc_ho >= 0.8 and ci_low_tab > 0.7 and ci_low_cur > 0.7 and hr_low > 1.0)
    refutes = includes_07 or hr_low <= 1.0
    verdict = "supports" if supports else ("refutes" if refutes else "inconclusive")
    out_sup = (auc_outcome[1] >= 0.8 and ci[(1, "outcome", "table")][0] > 0.7 and
               ci[(1, "outcome", "curve")][0] > 0.7 and
               hr["heldout_outcome"]["table"][0] > 1.0 and hr["heldout_outcome"]["curve"][0] > 1.0)
    res["verdict"] = verdict
    res["outcome_defined_heldout_sensitivity"] = "supports" if out_sup else "does_not_support"
    print("VERDICT primary_fixed_56_59=%s outcome_defined_sensitivity=%s" % (
        verdict, res["outcome_defined_heldout_sensitivity"]))
    final = {
        "ok": True, "task": "T-2037", "rows": 236, "start0_mismatches": 0,
        "start0_auc": round(auc_fixed[0], 4),
        "start0_ci_table": [round(x, 4) for x in ci[(0, "fixed", "table")]],
        "start0_ci_curve": [round(x, 4) for x in ci[(0, "fixed", "curve")]],
        "heldout_fixed_auc": round(auc_fixed[1], 4),
        "heldout_fixed_ci_table": [round(x, 4) for x in ci[(1, "fixed", "table")]],
        "heldout_fixed_ci_curve": [round(x, 4) for x in ci[(1, "fixed", "curve")]],
        "heldout_outcome_auc": round(auc_outcome[1], 4),
        "heldout_outcome_ci_table": [round(x, 4) for x in ci[(1, "outcome", "table")]],
        "heldout_outcome_ci_curve": [round(x, 4) for x in ci[(1, "outcome", "curve")]],
        "hr_late_start0": round(hr["start0_fixed"]["ratio"], 3),
        "hr_late_heldout_fixed": round(hr["heldout_fixed"]["ratio"], 3),
        "hr_late_heldout_outcome": round(hr["heldout_outcome"]["ratio"], 3),
        "verdict": verdict,
    }
    print(json.dumps(final, separators=(",", ":")))


if __name__ == "__main__":
    main()
