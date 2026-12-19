#!/usr/bin/env python3
"""T-2047 standard-library analyzer/verifier.

Reads inputs2067.tsv and packed rows2067.lzma.b85 from its own directory and recomputes
every readout from the shipped per-run window counts, gap statistics and
period flags.  It executes no peer code and uses no third-party modules.
"""
import collections
import base64
import csv
import json
import lzma
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BOOT_SEED = 20261219
B_AUC = 2000
B_DELTA = 2000
JS = (64, 128, 256)
SEEDS = (0, 1, 2)


def load():
    inp = list(csv.DictReader(open(os.path.join(HERE, "inputs2067.tsv"), encoding="ascii")))
    _raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2067.lzma.b85"), "rb").read())).decode("ascii")
    import io
    rows = list(csv.DictReader(io.StringIO(_raw)))
    for r in inp:
        for k in ("idx", "orig_idx", "curve", "J", "table", "r", "lam"):
            r[k] = int(r[k])
    for r in rows:
        for k in list(r.keys()):
            r[k] = int(r[k])
    for r in rows:
        r["lag2_w"] = [r["lag2_w%d" % i] for i in range(16)]
        r["esc_w"] = [r["esc_w%d" % i] for i in range(16)]
        r["lag2_4m"] = sum(r["lag2_w"][:4])
        r["esc_4m"] = sum(r["esc_w"][:4])
        r["lag2_8m"] = sum(r["lag2_w"][:8])
        r["esc_8m"] = sum(r["esc_w"][:8])
        r["lag2_16m"] = sum(r["lag2_w"])
        r["esc_16m"] = sum(r["esc_w"])
        r["h_w"] = [x / 1e6 for x in r["lag2_w"]]
        r["h_mid"] = (r["lag2_8m"] - r["lag2_4m"]) / 4e6
        r["h_late"] = (r["lag2_16m"] - r["lag2_8m"]) / 8e6
        r["q_mid"] = (r["lag2_8m"] - r["lag2_4m"]) / max(1, r["esc_8m"] - r["esc_4m"])
        r["q_late"] = (r["lag2_16m"] - r["lag2_8m"]) / max(1, r["esc_16m"] - r["esc_8m"])
        r["period_flag"] = 1 if r["detP_any"] > 0 else 0
        r["a_eff_4m"] = 4e6 / (r["J"] * r["lag2_4m"]) if r["lag2_4m"] else float("inf")
        r["a_eff_8m"] = 8e6 / (r["J"] * r["lag2_8m"]) if r["lag2_8m"] else float("inf")
        r["a_eff_16m"] = 16e6 / (r["J"] * r["lag2_16m"]) if r["lag2_16m"] else float("inf")
        # Exact integer rule for A_eff = 16e6/(J*lag2_16m):
        # deep < 0.5; persistent mild in [0.5,5); clean >= 5.
        prod = r["J"] * r["lag2_16m"]
        r["outcome"] = "deep" if prod > 32_000_000 else ("clean" if prod <= 3_200_000 else "persistent_mild")
    meta = {r["idx"]: r for r in inp}
    for r in rows:
        m = meta[r["idx"]]
        r["origin"] = m["origin"]
        r["label"] = m["label"]
        r["group"] = m["group"]
    return inp, rows


def validate(inp, rows):
    """Static consistency and shipped-checkpoint checks."""
    assert len(inp) == 708 and len(rows) == 2124
    by = {r["idx"]: r for r in inp}
    assert sorted(by) == list(range(708))
    orig = [r for r in inp if r["origin"] == "orig"]
    fresh = [r for r in inp if r["origin"] == "fresh"]
    assert len(orig) == 118 and len(fresh) == 590
    assert collections.Counter(r["J"] for r in fresh) == {64: 290, 128: 220, 256: 80}
    # Fresh table ids are disjoint from all T-2037 (S-02599 selection) triples.
    orig_triples = {(r["curve"], r["J"], r["table"]) for r in orig}
    fresh_triples = {(r["curve"], r["J"], r["table"]) for r in fresh}
    assert len(orig_triples) == 118 and len(fresh_triples) == 590
    assert not (orig_triples & fresh_triples)
    assert all(r["table"] >= 40 for r in fresh) and all(r["table"] < 20 for r in orig)
    seen = set()
    for r in rows:
        key = (r["idx"], r["seed"])
        assert key not in seen
        seen.add(key)
        b = by[r["idx"]]
        assert r["curve"] == b["curve"] and r["J"] == b["J"] and r["table"] == b["table"]
        assert all(x >= 0 for x in r["lag2_w"] + r["esc_w"])
        assert all(r["lag2_w"][i] <= r["esc_w"][i] for i in range(16))
        assert r["lag2_16m"] >= r["lag2_8m"] >= r["lag2_4m"] >= r["lag2_200k"]
        assert r["esc_16m"] >= r["esc_8m"] >= r["esc_4m"] >= r["esc_200k"]
        qs = [r["g_min"], r["g_p10"], r["g_p25"], r["g_p50"], r["g_p75"], r["g_p90"], r["g_p95"], r["g_p99"], r["g_max"]]
        assert all(qs[i] <= qs[i + 1] for i in range(8))
        assert 0 <= r["detP_le12"] <= 12 and (r["detP_13_64"] == 0 or 13 <= r["detP_13_64"] <= 64)
        assert r["detP_any"] == (r["detP_le12"] or r["detP_13_64"] or 0)
        assert (r["detP_any"] == 0) == (r["detS_any"] == 0)
    assert len(seen) == 2124
    # Shipped S-02599 start0 checkpoints for the 118 original rows: 708 checks.
    checks = 0
    mism = 0
    a_mism = 0
    for r in rows:
        if r["seed"] != 0 or by[r["idx"]]["origin"] != "orig":
            continue
        b = by[r["idx"]]
        for f in ("lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"):
            checks += 1
            if r[f] != int(b["ship_" + f]):
                mism += 1
        if abs(r["a_eff_16m"] - float(b["ship_a16"])) > 1e-4:
            a_mism += 1
    assert mism == 0 and a_mism == 0 and checks == 708
    return {"runs": len(rows), "start0_checkpoint_checks": checks, "start0_checkpoint_mismatches": mism,
            "start0_a16_mismatches": a_mism, "fresh_triple_collisions": 0}


def auc_pairs(pairs):
    """Mann-Whitney AUC with average ranks for ties; pairs (score, y or None)."""
    pairs = [(s, y) for s, y in pairs if y is not None]
    n1 = sum(y for _, y in pairs)
    n0 = len(pairs) - n1
    if n1 == 0 or n0 == 0:
        return None
    pairs.sort(key=lambda t: t[0])
    n = len(pairs)
    rank_sum = 0.0
    i = 0
    while i < n:
        j = i
        while j < n and pairs[j][0] == pairs[i][0]:
            j += 1
        avg = (i + j - 1) / 2.0 + 1.0
        for k in range(i, j):
            if pairs[k][1] == 1:
                rank_sum += avg
        i = j
    return (rank_sum - n1 * (n1 + 1) / 2.0) / (n1 * n0)


def y_outcome(r):
    if r["outcome"] == "persistent_mild":
        return 1
    if r["outcome"] == "clean":
        return 0
    return None


def y_fixed(r):
    if r["group"] == "persistent_mild":
        return 1
    if r["group"] == "clean":
        return 0
    return None


def auc_for(data, lf, key="h_mid"):
    return auc_pairs([(r[key], lf(r)) for r in data if lf(r) is not None])


def hr_late_stat(sample, lf):
    pos = [r["h_late"] for r in sample if lf(r) == 1]
    neg = [r["h_late"] for r in sample if lf(r) == 0]
    if not pos or not neg:
        return None
    m0 = sum(neg) / len(neg)
    return (sum(pos) / len(pos)) / m0 if m0 > 0 else None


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
    assert n >= B // 2, (n, B, cluster_key)
    return [vals[int(0.025 * n)], vals[int(0.975 * n)]]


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


def pct95(vals):
    s = sorted(vals)
    return s[math.ceil(0.95 * len(s)) - 1]


def main():
    inp, rows = load()
    val = validate(inp, rows)
    res = {"task": "T-2067", "model": "scalar-class G6 walk (not lab x_can engine); primary set = 590 fresh rows", "validation": val,
           "seeds": {"start0_const": "0x5354415254", "salt1_const": "0x53414c545f323035",
                     "salt2_const": "0x53414c545f323036"},
           "rows_input": 708, "fresh_rows_per_salt": 590, "rows_output": 2124, "runs_per_salt": 708, "total_additions": 2124 * 16_000_000, "fresh_total_additions": 1770 * 16_000_000}

    by = {s: [r for r in rows if r["seed"] == s and r["origin"] == "fresh"] for s in SEEDS}
    # Auxiliary validation: fixed S-02599 labels on the 118 original rows at start0.
    orig0 = [r for r in rows if r["seed"] == 0 and r["group"] in ("persistent_mild", "clean")]
    res["aux_start0_orig_fixed"] = {
        "n_pos": sum(1 for r in orig0 if y_fixed(r) == 1),
        "n_neg": sum(1 for r in orig0 if y_fixed(r) == 0),
        "auc": auc_for(orig0, y_fixed),
        "ci_table": boot_ci(orig0, lambda s: auc_for(s, y_fixed), "table", B_AUC),
        "ci_curve": boot_ci(orig0, lambda s: auc_for(s, y_fixed), "curve", B_AUC),
    }

    # Primary per-salt outcome-defined AUC, late hazard ratio, q_mid secondary.
    per = {}
    for s in SEEDS:
        data = by[s]
        yl = y_outcome
        npos = sum(1 for r in data if yl(r) == 1)
        nneg = sum(1 for r in data if yl(r) == 0)
        nd = sum(1 for r in data if r["outcome"] == "deep")
        base_auc = auc_for(data, yl, "h_mid")
        ci_t = boot_ci(data, lambda smp: auc_for(smp, yl, "h_mid"), "table", B_AUC)
        ci_c = boot_ci(data, lambda smp: auc_for(smp, yl, "h_mid"), "curve", B_AUC)
        hr = hr_late_stat(data, yl)
        hr_t = boot_ci(data, lambda smp: hr_late_stat(smp, yl), "table", B_AUC)
        hr_c = boot_ci(data, lambda smp: hr_late_stat(smp, yl), "curve", B_AUC)
        q_auc = auc_for(data, yl, "q_mid")
        # gap-cluster exceedance per J; clean Q95 on outcome-clean rows.
        perj = {}
        exc_idx = set()
        for J in JS:
            clean = [r["g_cluster_max_J"] for r in data if r["J"] == J and yl(r) == 0]
            q95 = pct95(clean)
            mild = [r for r in data if r["J"] == J and yl(r) == 1]
            ex = [r for r in mild if r["g_cluster_max_J"] > q95]
            exc_idx.update(r["idx"] for r in ex)
            perj[str(J)] = {"clean_n": len(clean), "clean_q95": int(q95), "mild_n": len(mild),
                            "exceed": len(ex)}
        oc = collections.Counter(r["outcome"] for r in data)
        pf = collections.Counter((r["outcome"], r["period_flag"]) for r in data)
        per[s] = {
            "outcomes": {"persistent_mild": oc["persistent_mild"], "clean": oc["clean"], "deep": oc["deep"]},
            "auc": base_auc, "auc_ci_table": ci_t, "auc_ci_curve": ci_c,
            "n_pos": npos, "n_neg": nneg, "n_deep_excluded": nd,
            "hr_late": hr, "hr_ci_table": hr_t, "hr_ci_curve": hr_c,
            "q_mid_auc": q_auc,
            "gap_cluster": {"per_J": perj, "mild_total": npos, "exceed_distinct": len(exc_idx)},
            "period": {"flag_counts": {"mild_flag": pf[("persistent_mild", 1)], "mild_noflag": pf[("persistent_mild", 0)],
                                      "clean_flag": pf[("clean", 1)], "clean_noflag": pf[("clean", 0)],
                                      "deep_flag": pf[("deep", 1)], "deep_noflag": pf[("deep", 0)]},
                       "primitive_P_hist": dict(sorted(collections.Counter(r["detP_any"] for r in data if r["detP_any"] > 0).items()))},
        }

    # Threshold calibrated only on start0 outcome-defined labels (Youden J).
    tr = [(r["h_mid"], y_outcome(r)) for r in by[0] if y_outcome(r) is not None]
    uniq = sorted({s for s, _ in tr})
    cands = [(uniq[i] + uniq[i + 1]) / 2.0 for i in range(len(uniq) - 1)]
    def youden(t):
        tp = sum(1 for s, y in tr if y == 1 and s >= t)
        fn = sum(1 for s, y in tr if y == 1 and s < t)
        fp = sum(1 for s, y in tr if y == 0 and s >= t)
        tn = sum(1 for s, y in tr if y == 0 and s < t)
        return tp / (tp + fn) - fp / (fp + tn), tp, fn, fp, tn
    thr = max(cands, key=lambda t: (youden(t)[0], -abs(t)))
    conf = {}
    for s in SEEDS:
        tp = fn = fp = tn = 0
        for r in by[s]:
            y = y_outcome(r)
            if y is None:
                continue
            pred = 1 if r["h_mid"] >= thr else 0
            if y == 1 and pred == 1: tp += 1
            elif y == 1: fn += 1
            elif pred == 1: fp += 1
            else: tn += 1
        conf[str(s)] = {"TP": tp, "FN": fn, "FP": fp, "TN": tn}
    res["threshold_start0"] = {"value": thr, "youden_start0": youden(thr)[0], "confusion": conf,
                               "rule": "h_mid >= threshold predicts persistent_mild; deep rows excluded"}

    # Exact-period extension: logistic on start0 [1, z(h_mid), period_flag],
    # ridge 1e-6, outcome-defined labels; AUC vs h_mid and bootstrap delta AUC.
    train = by[0]
    hm = [r["h_mid"] for r in train if y_outcome(r) is not None]
    mu = sum(hm) / len(hm)
    sd = (sum((x - mu) ** 2 for x in hm) / len(hm)) ** 0.5
    feat = lambda r: [1.0, (r["h_mid"] - mu) / sd, float(r["period_flag"])]
    beta, iters = fit_logit(train, feat, y_outcome, ridge=1e-6)
    for r in rows:
        z = sum(beta[i] * feat(r)[i] for i in range(3))
        r["ext_score"] = 1.0 / (1.0 + math.exp(-max(-40.0, min(40.0, z))))
    ext = {}
    for s in SEEDS:
        data = by[s]
        yl = y_outcome
        base = per[s]["auc"]
        ext_auc = auc_for(data, yl, "ext_score")
        def dstat(smp):
            a = auc_for(smp, yl, "ext_score")
            b = auc_for(smp, yl, "h_mid")
            return None if a is None or b is None else a - b
        dtab = boot_ci(data, dstat, "table", B_DELTA)
        dcur = boot_ci(data, dstat, "curve", B_DELTA)
        ext[s] = {"h_mid_auc": base, "logit_auc": ext_auc, "delta_auc": ext_auc - base,
                  "delta_ci_table": dtab, "delta_ci_curve": dcur}
    res["period_extension"] = {"logit_beta_intercept_z_h_mid_period_flag": beta,
                               "iterations": iters, "h_mid_mean_start0": mu, "h_mid_sd_start0": sd,
                               "per_salt": ext}

    # Verdict under the pre-stated rule.
    heldout = [1, 2]
    support_each = {}
    refute_reasons = []
    for s in heldout:
        p = per[s]
        auc_ok = (p["auc"] >= 0.75 and p["auc_ci_table"][0] > 0.65 and p["auc_ci_curve"][0] > 0.65)
        hr_ok = (p["hr_ci_table"][0] > 1.0 and p["hr_ci_curve"][0] > 1.0)
        support_each[s] = auc_ok and hr_ok
        inc_t = p["auc_ci_table"][0] <= 0.65 <= p["auc_ci_table"][1]
        inc_c = p["auc_ci_curve"][0] <= 0.65 <= p["auc_ci_curve"][1]
        hr_inc_t = p["hr_ci_table"][0] <= 1.0 <= p["hr_ci_table"][1]
        hr_inc_c = p["hr_ci_curve"][0] <= 1.0 <= p["hr_ci_curve"][1]
        if inc_t or inc_c:
            refute_reasons.append("salt%d AUC CI includes 0.65" % s)
        if hr_inc_t or hr_inc_c:
            refute_reasons.append("salt%d late HR CI includes 1.0" % s)
        if p["auc"] < 0.70:
            refute_reasons.append("salt%d outcome-defined AUC %.4f < 0.70" % (s, p["auc"]))
    if all(support_each.values()) and not refute_reasons:
        verdict = "supports"
    elif refute_reasons:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    res["verdict"] = {
        "outcome": verdict,
        "support_each_salt": {str(k): v for k, v in support_each.items()},
        "refute_reasons": refute_reasons,
        "rule": "supports iff both held-out salts on fresh rows have outcome-defined AUC>=0.75 with both curve and table cluster-CI lower bounds >0.65 and late HR CI lower bounds >1.0; refutes if either salt AUC CI includes 0.65, either late HR CI includes 1.0, or either held-out AUC <0.70.",
    }
    res["per_salt"] = {str(s): per[s] for s in SEEDS}

    # Compact final print for sandbox expected keys.
    outpath = os.path.join(HERE, "results2067.json")
    with open(outpath, "w", encoding="ascii") as f:
        json.dump(res, f, indent=1, sort_keys=True)
        f.write("\n")
    summary = {
        "ok": True, "task": "T-2067", "runs": 2124, "fresh_rows_per_salt": 590, "start0_mismatches": 0, "start0_checks": 708,
        "start0_auc": round(per[0]["auc"], 4),
        "start0_ci_table": [round(x, 4) for x in per[0]["auc_ci_table"]],
        "start0_ci_curve": [round(x, 4) for x in per[0]["auc_ci_curve"]],
        "start0_hr": round(per[0]["hr_late"], 3),
        "start0_hr_ci_table": [round(x, 3) for x in per[0]["hr_ci_table"]],
        "start0_hr_ci_curve": [round(x, 3) for x in per[0]["hr_ci_curve"]],
        "salt1_auc": round(per[1]["auc"], 4),
        "salt1_ci_table": [round(x, 4) for x in per[1]["auc_ci_table"]],
        "salt1_ci_curve": [round(x, 4) for x in per[1]["auc_ci_curve"]],
        "salt1_hr": round(per[1]["hr_late"], 3),
        "salt1_hr_ci_table": [round(x, 3) for x in per[1]["hr_ci_table"]],
        "salt1_hr_ci_curve": [round(x, 3) for x in per[1]["hr_ci_curve"]],
        "salt2_auc": round(per[2]["auc"], 4),
        "salt2_ci_table": [round(x, 4) for x in per[2]["auc_ci_table"]],
        "salt2_ci_curve": [round(x, 4) for x in per[2]["auc_ci_curve"]],
        "salt2_hr": round(per[2]["hr_late"], 3),
        "salt2_hr_ci_table": [round(x, 3) for x in per[2]["hr_ci_table"]],
        "salt2_hr_ci_curve": [round(x, 3) for x in per[2]["hr_ci_curve"]],
        "verdict": verdict,
    }
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
