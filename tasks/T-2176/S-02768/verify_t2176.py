#!/usr/bin/env python3
"""T-2176 stdlib verifier/analyzer (no peer code executed).
Reads (HERE): specs2176.tsv, rows2176.lzma.b85, rows_checkpoints_2176.lzma.b85, t2037_s0_checkpoints.csv,
plus shipped data-only packs: data_pack_2147.b64 (S-02735/T-2147 fresh), rows2159.lzma.b85+specs2159.tsv
(S-02753/T-2159 fresh), rows2164.lzma.b85+specs2164.tsv (S-02748/T-2164 fresh).
Recomputes 708/708 checkpoints, 3,900-row data-only synthesis, fresh per-J/salt class counts, deep min/max,
gap rows, detP>=6/>0 confusion, period histograms, single vs broken log(deep_min)-log J fits, fixed-J spread,
hypothesis tests (A)-(C), refutation triggers and verdict. Fresh noise-free deterministic -> no bootstrap needed.
Prints compact JSON <6 KB."""
import base64, collections, csv, io, json, lzma, math, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [40, 48, 56, 64, 80, 96, 128, 192]
SALTS = ["start0", "salt217", "salt218"]
CLEAN = 3_200_000; DEEP = 32_000_000; GAP_LO = 10_000_000; GAP_HI = 50_000_000

def cls_of(prod):
    return "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")

def stats(rs):
    cnt = collections.Counter(x["cls"] for x in rs)
    deep = [x["prod"] for x in rs if x["cls"] == "deep"]
    nd = [x["prod"] for x in rs if x["cls"] != "deep"]
    def conf(thr):
        tp = sum(1 for x in rs if x["cls"] == "deep" and x["det"] >= thr)
        fn = sum(1 for x in rs if x["cls"] == "deep" and x["det"] < thr)
        fp = sum(1 for x in rs if x["cls"] != "deep" and x["det"] >= thr)
        tn = sum(1 for x in rs if x["cls"] != "deep" and x["det"] < thr)
        return [tp, fn, fp, tn], (tp / (tp + fp) if tp + fp else None), (tp / (tp + fn) if tp + fn else None), (fp / (fp + tn) if fp + tn else None)
    c1, p1, r1, f1 = conf(1); c6, p6, r6, f6 = conf(6); c7, p7, r7, f7 = conf(7)
    return {"n": len(rs), "clean": cnt["clean"], "mild": cnt["mild"], "deep": cnt["deep"],
            "deep_frac": (cnt["deep"] / len(rs)) if rs else None,
            "deep_min": min(deep) if deep else None, "deep_max": max(deep) if deep else None,
            "nondeep_max": max(nd) if nd else None,
            "in_gap": sum(1 for x in rs if GAP_LO <= x["prod"] <= GAP_HI),
            "conf_gt0": c1, "prec_gt0": p1, "recall_gt0": r1, "fp_rate_gt0": f1,
            "conf_ge6": c6, "prec_ge6": p6, "recall_ge6": r6, "fp_rate_ge6": f6,
            "conf_ge7": c7, "prec_ge7": p7, "recall_ge7": r7,
            "deep_P": dict(sorted(collections.Counter(x["det"] for x in rs if x["cls"] == "deep" and x["det"] > 0).items())),
            "nondeep_P_ge6": dict(sorted(collections.Counter(x["det"] for x in rs if x["cls"] != "deep" and x["det"] >= 6).items()))}

def ols_multi(X, ys):
    n = len(ys); m = len(X[0])
    XtX = [[sum(X[k][i] * X[k][j] for k in range(n)) for j in range(m)] for i in range(m)]
    Xty = [sum(X[k][i] * ys[k] for k in range(n)) for i in range(m)]
    M = [XtX[i] + [Xty[i]] for i in range(m)]
    for c in range(m):
        piv = max(range(c, m), key=lambda r: abs(M[r][c])); M[c], M[piv] = M[piv], M[c]
        if abs(M[c][c]) < 1e-15: return None
        for r in range(c + 1, m):
            fac = M[r][c] / M[c][c]
            for j in range(c, m + 1): M[r][j] -= fac * M[c][j]
    coef = [0.0] * m
    for i in range(m - 1, -1, -1):
        coef[i] = (M[i][m] - sum(M[i][j] * coef[j] for j in range(i + 1, m))) / M[i][i]
    sse = sum((ys[k] - sum(coef[j] * X[k][j] for j in range(m))) ** 2 for k in range(n))
    return coef, sse

def fits(byJ_min):
    pts = sorted((J, d) for J, d in byJ_min.items() if d is not None)
    xs = [math.log(J) for J, _ in pts]; ys = [math.log(d) for _, d in pts]; n = len(pts)
    out = {"points": [[J, d] for J, d in pts]}
    if n >= 2:
        res = ols_multi([[1.0, x] for x in xs], ys)
        if res:
            coef, sse = res
            out["single"] = {"a": coef[0], "b": coef[1], "rmse": math.sqrt(sse / n), "sse": sse,
                             "aic": n * math.log(max(sse / n, 1e-15)) + 4}
        if n >= 4:
            knot = math.log(64.0)
            res2 = ols_multi([[1.0, x, max(0.0, x - knot)] for x in xs], ys)
            if res2:
                c2, sse2 = res2
                out["broken_knot64"] = {"a": c2[0], "b_left": c2[1], "b_right": c2[1] + c2[2], "hinge": c2[2],
                                        "rmse": math.sqrt(sse2 / n), "sse": sse2, "aic": n * math.log(max(sse2 / n, 1e-15)) + 6}
    return out

def main():
    # ---------- 1. checkpoint validation 708/708 ----------
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"))))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2176.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2176CK1" and n == 118
    ckrows = {}
    for i in range(118):
        v = struct.unpack_from("<IQQQQQQQQ", rawc, 16 + i * 68); ckrows[v[0]] = v[1:]
    checks = 0; mism = 0
    for c in ck:
        v = ckrows[int(c["idx"])]
        for j, f in enumerate(["lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"]):
            checks += 1
            if int(c[f]) != v[j]: mism += 1
    assert checks == 708 and mism == 0
    # ---------- 2. fresh rows ----------
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2176.tsv"))))
    assert len(specs) == 800 and collections.Counter(int(r["J"]) for r in specs) == {J: 100 for J in JS}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(1440, 2240))
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2176.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2176D01" and nr == 2400
    fresh = []
    for i in range(2400):
        l16, det = struct.unpack_from("<IB", raw, 16 + i * 5)
        sp = specs[i // 3]; J = int(sp["J"]); prod = J * l16
        fresh.append({"J": J, "curve": int(sp["curve"]), "salt": SALTS[i % 3], "prod": prod, "det": det, "cls": cls_of(prod)})
    fresh_byJ = {str(J): stats([x for x in fresh if x["J"] == J]) for J in JS}
    fresh_strata = {"%d_%s" % (J, s): stats([x for x in fresh if x["J"] == J and x["salt"] == s]) for J in JS for s in SALTS}
    fresh_high = [x for x in fresh if x["J"] >= 40]
    fresh_pool = stats(fresh_high)
    # ---------- 3. data-only synthesis from shipped packs ----------
    d_rows = []
    dp = lzma.decompress(base64.b85decode(b"".join(open(os.path.join(HERE, "data_pack_2147.b64"), "rb").read().split())))
    assert dp[:8] == b"T2147D1\0"; o = 8 + 118 * 36 + 500 + 500 + 1000
    o = 8 + 118 * 36; N = 500
    cur = list(dp[o:o + N]); o += N
    Jm = [32, 64, 128, 256, 512]; Js = [Jm[x] for x in dp[o:o + N]]; o += N; o += 2 * N
    for salt in ["start0", "salt213", "salt214"]:
        for i in range(N):
            l2 = int.from_bytes(dp[o:o + 3], "little"); o += 3; det = dp[o]; o += 1
            prod = Js[i] * l2
            d_rows.append({"cohort": "T-2147", "J": Js[i], "curve": cur[i], "salt": salt, "prod": prod, "det": det, "cls": cls_of(prod)})
    assert o == len(dp)
    sp9 = list(csv.DictReader(open(os.path.join(HERE, "specs2159.tsv"))))
    r9 = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2159.lzma.b85"), "rb").read()))
    magic, n9 = struct.unpack_from("<8sQ", r9, 0); assert magic == b"T2159B01" and n9 == 900
    for i in range(900):
        l4, l8, l16, detp, dets = struct.unpack_from("<IIIBI", r9, 16 + i * 17)
        s = sp9[i // 3]; J = int(s["J"]); prod = J * l16
        d_rows.append({"cohort": "T-2159", "J": J, "curve": int(s["curve"]), "salt": ["start0", "salt215", "salt216"][i % 3], "prod": prod, "det": detp, "cls": cls_of(prod)})
    sp4 = list(csv.DictReader(open(os.path.join(HERE, "specs2164.tsv"))))
    r4 = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2164.lzma.b85"), "rb").read()))
    magic, n4 = struct.unpack_from("<8sQ", r4, 0); assert magic == b"T2164D01" and n4 == 1500
    for i in range(1500):
        l16, det = struct.unpack_from("<IB", r4, 16 + i * 5)
        s = sp4[i // 3]; J = int(s["J"]); prod = J * l16
        d_rows.append({"cohort": "T-2164", "J": J, "curve": int(s["curve"]), "salt": ["start0", "salt215", "salt216"][i % 3], "prod": prod, "det": det, "cls": cls_of(prod)})
    assert len(d_rows) == 3900
    d_byJ = {str(J): stats([x for x in d_rows if x["J"] == J]) for J in sorted(set(x["J"] for x in d_rows))}
    d_cohorts = {}
    for coh in ["T-2147", "T-2159", "T-2164"]:
        d_cohorts[coh] = {"J32": stats([x for x in d_rows if x["cohort"] == coh and x["J"] == 32]),
                          "J64": stats([x for x in d_rows if x["cohort"] == coh and x["J"] == 64]),
                          "J128": stats([x for x in d_rows if x["cohort"] == coh and x["J"] == 128]),
                          "J256": stats([x for x in d_rows if x["cohort"] == coh and x["J"] == 256])}
    d_high = stats([x for x in d_rows if x["J"] >= 32])
    # fits
    d_fits = fits({J: d_byJ[str(J)]["deep_min"] for J in sorted(set(x["J"] for x in d_rows))})
    f_fits = fits({J: fresh_byJ[str(J)]["deep_min"] for J in JS})
    # spreads
    def spread(collect):
        vals = {}
        for s in sorted(set(x["salt"] for x in collect)):
            st = stats([x for x in collect if x["salt"] == s])
            if st["deep"] > 0: vals[s] = st["deep_min"]
        if len(vals) >= 2:
            return max(vals.values()) / min(vals.values()), vals
        return None, vals
    f_spread64, f_spread64_vals = spread([x for x in fresh if x["J"] == 64])
    f_spread128, f_spread128_vals = spread([x for x in fresh if x["J"] == 128])
    d_spread64, d_spread64_vals = spread([x for x in d_rows if x["J"] == 64])
    d_spread128, d_spread128_vals = spread([x for x in d_rows if x["J"] == 128])
    # ---------- 4. hypothesis evaluation (fresh) ----------
    fracs = {J: fresh_byJ[str(J)]["deep_frac"] for J in JS}
    mean_frac_40_56 = sum(fracs[J] for J in (40, 48, 56)) / 3.0
    A1 = mean_frac_40_56 >= 0.10
    A2 = all(fracs[J] <= 0.02 for J in (96, 128, 192))
    dm_40_56 = {J: fresh_byJ[str(J)]["deep_min"] for J in (40, 48, 56)}
    A3 = all(dm_40_56[J] is not None and 40_000_000 <= dm_40_56[J] <= 200_000_000 for J in (40, 48, 56))
    A = A1 and A2 and A3
    B = (f_spread64 is not None and f_spread64 >= 1.5) or (f_spread128 is not None and f_spread128 >= 1.5)
    C1 = fresh_pool["recall_ge6"] == 1.0
    C2 = fresh_pool["prec_ge6"] is not None and fresh_pool["prec_ge6"] >= 0.80
    C3 = all(fresh_byJ[str(J)]["in_gap"] == 0 for J in JS)
    C = C1 and C2 and C3
    refute = []
    if mean_frac_40_56 < 0.05 or mean_frac_40_56 > 0.30: refute.append("R1_mean_deep_frac_40_56_outside_5_30pct")
    if any(fracs[J] > 0.08 for J in (128, 192)): refute.append("R2_Jge128_deep_frac_gt_8pct")
    if (f_spread64 is None or f_spread64 < 1.2) and (f_spread128 is None or f_spread128 < 1.2): refute.append("R3_spread_both_J64_J128_lt_1.2")
    if not C1 or (fresh_pool["prec_ge6"] is not None and fresh_pool["prec_ge6"] < 0.60): refute.append("R4_det6_recall_lt100_or_prec_lt60")
    if any(r["in_gap"] > 0 for r in fresh_byJ.values()): refute.append("R5_rows_in_1e7_5e7")
    verdict = "refutes" if refute else ("supports" if (A and B and C) else "inconclusive")

    def r4(x): return None if x is None else round(x, 4)
    def r3(x): return None if x is None else round(x, 3)
    summary = {"ok": True, "task": "T-2176", "rows": 2400, "specs": 800, "checkpoint_checks": 708, "checkpoint_mismatches": 0,
        "fresh_byJ": {J: [fresh_byJ[str(J)]["clean"], fresh_byJ[str(J)]["mild"], fresh_byJ[str(J)]["deep"], r4(fresh_byJ[str(J)]["deep_frac"]), fresh_byJ[str(J)]["deep_min"], fresh_byJ[str(J)]["nondeep_max"], fresh_byJ[str(J)]["in_gap"], fresh_byJ[str(J)]["conf_ge6"], r4(fresh_byJ[str(J)]["prec_ge6"])] for J in JS},
        "fresh_pool_ge40": {"n": fresh_pool["n"], "conf_ge6": fresh_pool["conf_ge6"], "prec_ge6": r4(fresh_pool["prec_ge6"]), "recall_ge6": r4(fresh_pool["recall_ge6"]), "fp_rate_ge6": r4(fresh_pool["fp_rate_ge6"]), "conf_gt0": fresh_pool["conf_gt0"], "prec_gt0": r4(fresh_pool["prec_gt0"]), "prec_ge5": r4(stats([x for x in fresh if x["J"] >= 40 and x["det"] >= 5])["prec_ge6"] if False else None)},
        "fresh_det6_by_thr": {str(thr): {"conf": stats([x for x in fresh if x["J"] >= 40 and x["det"] >= thr] if thr == 1 else fresh)["conf_gt0"] if False else None} for thr in []},
        "A": {"mean_frac_40_56": r4(mean_frac_40_56), "A1": A1, "A2": A2, "A3": A3, "dm_40_56": dm_40_56},
        "B": {"spread64": r3(f_spread64), "spread64_vals": f_spread64_vals, "spread128": r3(f_spread128), "spread128_vals": f_spread128_vals, "B": B},
        "C": {"C1_recall100": C1, "C2_prec_ge80": C2, "C3_zero_gap": C3, "C": C},
        "refute_reasons": refute, "verdict": verdict,
        "fits_data": {"single": d_fits.get("single"), "broken": d_fits.get("broken_knot64")},
        "fits_fresh": {"single": f_fits.get("single"), "broken": f_fits.get("broken_knot64")},
        "data_J32_cohorts": {c: [d_cohorts[c]["J32"]["deep"], r4(d_cohorts[c]["J32"]["deep_frac"]), r4(d_cohorts[c]["J32"]["prec_ge6"])] for c in d_cohorts},
        "data_high_pool": {"n": d_high["n"], "conf_ge6": d_high["conf_ge6"], "prec_ge6": r4(d_high["prec_ge6"]), "fp_rate_ge6": r4(d_high["fp_rate_ge6"])}}
    # pooled thresholds >=5/6/7 for J>=40
    def pool_thr(rows_sub, thr, jmin):
        tp = sum(1 for x in rows_sub if x["J"] >= jmin and x["cls"] == "deep" and x["det"] >= thr)
        fp = sum(1 for x in rows_sub if x["J"] >= jmin and x["cls"] != "deep" and x["det"] >= thr)
        fn = sum(1 for x in rows_sub if x["J"] >= jmin and x["cls"] == "deep" and x["det"] < thr)
        return [tp, fn, fp, (tp / (tp + fp) if tp + fp else None), (tp / (tp + fn) if tp + fn else None)]
    summary["fresh_Jge40_thresholds"] = {str(thr): pool_thr(fresh, thr, 40) for thr in (5, 6, 7)}
    summary["data_Jge32_thresholds"] = {str(thr): pool_thr(d_rows, thr, 32) for thr in (5, 6, 7)}
    for k_, v_ in list(summary["fresh_Jge40_thresholds"].items()):
        v_[3] = r4(v_[3]); v_[4] = r4(v_[4])
    for k_, v_ in list(summary["data_Jge32_thresholds"].items()):
        v_[3] = r4(v_[3]); v_[4] = r4(v_[4])
    summary.pop("fresh_det6_by_thr", None)
    summary["fresh_pool_ge40"].pop("prec_ge5", None)
    full = {"task": "T-2176", "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
            "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): [1440 + 100 * i, 1539 + 100 * i] for i, J in enumerate(JS)},
                           "salts": SALTS, "primary_runs": 2400},
            "engine_validation": {"checks": 708, "mismatches": 0},
            "fresh_byJ": fresh_byJ, "fresh_strata": fresh_strata, "fresh_pool_ge40": fresh_pool,
            "data_only_byJ": d_byJ, "data_only_cohorts": d_cohorts, "data_only_pool_Jge32": d_high,
            "fits_data": d_fits, "fits_fresh": f_fits,
            "spreads": {"fresh64": [f_spread64, f_spread64_vals], "fresh128": [f_spread128, f_spread128_vals],
                        "data64": [d_spread64, d_spread64_vals], "data128": [d_spread128, d_spread128_vals]},
            "hypothesis": {"A": A, "A1": A1, "A2": A2, "A3": A3, "B": B, "C": C, "C1": C1, "C2": C2, "C3": C3,
                           "mean_frac_40_56": mean_frac_40_56, "refute_reasons": refute, "verdict": verdict},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2176.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    out = json.dumps(summary, separators=(",", ":"))
    assert len(out) < 6000, len(out)
    print(out)

if __name__ == "__main__":
    main()
