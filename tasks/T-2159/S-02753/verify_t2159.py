#!/usr/bin/env python3
"""T-2159 stdlib verifier/analyzer (no peer code executed).
Reads specs2159.tsv, rows2159.lzma.b85, rows_checkpoints_2159.lzma.b85, t2037_s0_checkpoints.csv.
Recomputes: 708/708 engine checkpoint validation, prod=J*lag2_16m, class counts, gap endpoints,
[1e7,5e7] counts, periodic-flag confusion and P histogram per J/salt stratum and per J,
secondary deep-min trend vs J, verdict from the pre-stated rule. Prints compact JSON <6 KB."""
import base64, collections, csv, json, lzma, math, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32]
SALTS = ["start0", "salt215", "salt216"]
CLEAN = 3_200_000
DEEP = 32_000_000
GAP_LO = 10_000_000
GAP_HI = 50_000_000
DEEP_MIN = 50_000_000


def main():
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2159.tsv"))))
    assert len(specs) == 300
    assert collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(640, 940))
    # 1. engine checkpoint validation 708/708
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"))))
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2159.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", raw, 0)
    assert magic == b"T2159CK1" and n == 118
    ckrows = {}
    for i in range(118):
        vals = struct.unpack_from("<IQQQQQQQQ", raw, 16 + i * 68)
        ckrows[vals[0]] = vals[1:]
    checks = 0; mism = 0
    for c in ck:
        v = ckrows[int(c["idx"])]
        for j, f in enumerate(["lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"]):
            checks += 1
            if int(c[f]) != v[j]: mism += 1
    assert checks == 708 and mism == 0
    # 2. decode primary rows
    raw2 = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2159.lzma.b85"), "rb").read()))
    magic2, nr = struct.unpack_from("<8sQ", raw2, 0)
    assert magic2 == b"T2159B01" and nr == 900
    rows = []
    for i in range(900):
        l4, l8, l16, detp, dets = struct.unpack_from("<IIIBI", raw2, 16 + i * 17)
        sp = specs[i // 3]; salt = SALTS[i % 3]
        J = int(sp["J"])
        prod = J * l16
        label = "clean" if prod <= CLEAN else ("mild" if prod <= DEEP else "deep")
        rows.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "table": int(sp["table"]),
                     "salt": salt, "l4": l4, "l8": l8, "l16": l16, "prod": prod, "label": label,
                     "detp": detp, "dets": dets, "flag": detp > 0})
    def stats(rs):
        cnt = collections.Counter(r["label"] for r in rs)
        nondeep = [r["prod"] for r in rs if r["label"] != "deep"]
        deep = [r["prod"] for r in rs if r["label"] == "deep"]
        nondeep_max = max(nondeep) if nondeep else None
        deep_min = min(deep) if deep else None
        factor = (deep_min / nondeep_max) if (deep_min is not None and nondeep_max not in (None, 0)) else None
        in_gap = sum(1 for r in rs if GAP_LO <= r["prod"] <= GAP_HI)
        TP = sum(1 for r in rs if r["label"] == "deep" and r["flag"])
        FN = sum(1 for r in rs if r["label"] == "deep" and not r["flag"])
        FP = sum(1 for r in rs if r["label"] != "deep" and r["flag"])
        TN = sum(1 for r in rs if r["label"] != "deep" and not r["flag"])
        hist_deep = dict(sorted(collections.Counter(r["detp"] for r in rs if r["label"] == "deep" and r["flag"]).items()))
        hist_nondeep = dict(sorted(collections.Counter(r["detp"] for r in rs if r["label"] != "deep" and r["flag"]).items()))
        return {"rows": len(rs), "clean": cnt["clean"], "mild": cnt["mild"], "deep": cnt["deep"],
                "nondeep_max": nondeep_max, "deep_min": deep_min,
                "factor": None if factor is None else round(factor, 4), "in_1e7_5e7": in_gap,
                "TP": TP, "FN": FN, "FP": FP, "TN": TN,
                "flag_hist_deep": hist_deep, "flag_hist_nondeep": hist_nondeep}
    strata = {}
    for J in JS:
        for s in SALTS:
            strata["%d_%s" % (J, s)] = stats([r for r in rows if r["J"] == J and r["salt"] == s])
    per_J = {str(J): stats([r for r in rows if r["J"] == J]) for J in JS}
    # 3. apply pre-stated rule
    refute = []
    support_fail = []
    for key, st in strata.items():
        if st["in_1e7_5e7"] > 0: refute.append(key + ":rows_in_1e7_5e7")
        if st["nondeep_max"] is not None and st["nondeep_max"] > GAP_LO: refute.append(key + ":nondeep_max_gt_1e7")
        if st["FN"] > 0: refute.append(key + ":deep_unflagged")
        if st["deep_min"] is not None and st["deep_min"] < DEEP_MIN: refute.append(key + ":deep_min_lt_5e7")
        if st["in_1e7_5e7"] > 0 or (st["nondeep_max"] is not None and st["nondeep_max"] > GAP_LO) or st["FN"] > 0 or (st["deep_min"] is not None and st["deep_min"] < DEEP_MIN):
            support_fail.append(key)
        if st["factor"] is not None and st["factor"] < 10: support_fail.append(key + ":factor_lt_10")
    verdict = "refutes" if refute else ("supports" if not support_fail else "inconclusive")
    # 4. secondary deep-min vs J trend across 9 strata (OLS log deep_min on log J)
    pts = [(r["J"], st["deep_min"]) for key, st in strata.items() for r in [next(x for x in rows if "%d_%s" % (x["J"], x["salt"]) == key)] if st["deep_min"] is not None]
    xs = [math.log(j) for j, _ in pts]; ys = [math.log(d) for _, d in pts]
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    beta = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    # simple OLS SE and 95% t-ish interval (df=7)
    resid = [y - (my + beta * (x - mx)) for x, y in zip(xs, ys)]
    s2 = sum(r * r for r in resid) / (n - 2)
    se = math.sqrt(s2 / sum((x - mx) ** 2 for x in xs))
    t975 = 2.365  # df=7
    summary = {
        "ok": True, "task": "T-2159", "rows": 900, "specs": 300, "checkpoint_checks": checks, "checkpoint_mismatches": 0,
        "strata": {k: [v["clean"], v["mild"], v["deep"], v["nondeep_max"], v["deep_min"], v["factor"], v["in_1e7_5e7"], v["TP"], v["FN"], v["FP"], v["TN"]] for k, v in strata.items()},
        "per_J": {J: [v["clean"], v["mild"], v["deep"], v["nondeep_max"], v["deep_min"], v["factor"], v["in_1e7_5e7"], v["TP"], v["FN"], v["FP"], v["TN"]] for J, v in per_J.items()},
        "deep_min_slope_logJ": round(beta, 4), "deep_min_slope_ci95": [round(beta - t975 * se, 4), round(beta + t975 * se, 4)],
        "refute_reasons": refute[:20], "n_refute_reasons": len(refute),
        "support_failures": support_fail[:20], "n_support_failures": len(support_fail),
        "verdict": verdict,
    }
    full = {"task": "T-2159", "model": "scalar-class G6 walk (mu6 fold, lags 2..12, index+1 escape, passive sustained-3P period detector P=1..64), 44-bit curves; 900 primary runs; no wall-clock or o(sqrt(r)) claim",
            "grid": {"J": JS, "salts": {"start0": "0x0000005354415254", "salt215": "0x53414c545f323135", "salt216": "0x53414c545f323136"},
                     "curves": 20, "rows_per_J": 100, "table_blocks": {"8": [640, 739], "16": [740, 839], "32": [840, 939]},
                     "rows_total": 900},
            "engine_validation": {"checks": 708, "mismatches": 0, "rows": 118},
            "strata": strata, "per_J": per_J,
            "secondary_deep_min_vs_J": {"points": [[j, d] for j, d in pts], "slope_loglog": beta, "se": se,
                                        "note": "T-2147 reported J=32 deep min 63,230,528 and factor 17.896 at J=32; T-2147 J=64 reference for comparison"},
            "verdict": {"outcome": verdict, "refute_reasons": refute, "support_failures": support_fail,
                        "rule": "refuted by any row prod in [1e7,5e7], any nondeep prod>1e7, any deep unflagged, or any deep min<5e7 in a stratum with deep rows; supports if none of those and factor>=10 in every stratum with both nondeep and deep rows"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2159.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    out = json.dumps(summary, separators=(",", ":"))
    assert len(out) < 6000, len(out)
    print(out)


if __name__ == "__main__":
    main()
