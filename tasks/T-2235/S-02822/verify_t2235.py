#!/usr/bin/env python3
"""T-2235 stdlib verifier/analyzer (fresh + 8-pack data-only synthesis; no peer code).
Recomputes checkpoints, classes, J-tiered magnitude gate A vs fixed-4M B vs
ungated C, per J/salt/pooled confusions, l16 deep-vs-FP ranges, deep/FP period
histograms, tier threshold sensitivity, paired curve-cluster bootstrap CIs
(2000 reps, seed 20261219), eight-pack data-only synthesis and verdict.
Prints compact JSON (<6 KB) and writes results_t2235.json."""
import base64, collections, csv, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32, 64, 128]; SALTS = ["start0", "salt227", "salt228"]
CLEAN = 3_200_000; DEEP = 32_000_000
TH_DEFAULT = (4_000_000, 2_100_000, 1_000_000)
BLOCKS = {8: (3840, 3939), 16: (3940, 4039), 32: (4040, 4139), 64: (4140, 4239), 128: (4240, 4339)}
DO_TOTAL = 12300


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def median(v): return pct(v, 0.5)


def cint(v):
    v = [x for x in v if x is not None]
    if not v: return [None, None]
    return [round(pct(v, 0.025), 4), round(pct(v, 0.975), 4)]


def raw2(x): return None if x is None else round(x, 4)


def gate_eval(g, r, th=TH_DEFAULT):
    if r["det"] < 6: return False
    if g == "C": return True
    if g == "B": return r["l16"] >= th[0]
    if g == "A":
        J = r["J"]; l16 = r["l16"]
        if J == 8: return l16 >= th[0]
        if J == 16: return l16 >= th[1]
        return l16 >= th[2]
    raise ValueError(g)


def stats(rows, g, th=TH_DEFAULT):
    tp = fn = fp = tn = 0
    for r in rows:
        pos = r["cls"] == "deep"; v = gate_eval(g, r, th)
        if pos and v: tp += 1
        elif pos and not v: fn += 1
        elif (not pos) and v: fp += 1
        else: tn += 1
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn, "precision": raw2(prec), "recall": raw2(rec), "fp_rate": raw2(fpr)}


def compact(s): return [s["tp"], s["fn"], s["fp"], s["tn"], s["precision"], s["recall"]]


def paired_boot(rows):
    byA = [[0, 0, 0] for _ in range(20)]  # tp, fn, fp
    byB = [[0, 0, 0] for _ in range(20)]
    for r in rows:
        c = r["curve"]; pos = r["cls"] == "deep"
        a = gate_eval("A", r); b = gate_eval("B", r)
        if pos and a: byA[c][0] += 1
        elif pos and not a: byA[c][1] += 1
        elif (not pos) and a: byA[c][2] += 1
        if pos and b: byB[c][0] += 1
        elif pos and not b: byB[c][1] += 1
    rng = random.Random(20261219)
    gains = []; arec = []; aprec = []; brec = []
    for _ in range(2000):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        a_tp = a_fn = a_fp = b_tp = b_fn = 0
        for c in range(20):
            m = mult[c]
            if m:
                a_tp += byA[c][0] * m; a_fn += byA[c][1] * m; a_fp += byA[c][2] * m
                b_tp += byB[c][0] * m; b_fn += byB[c][1] * m
        rA = a_tp / (a_tp + a_fn) if a_tp + a_fn else None
        rB = b_tp / (b_tp + b_fn) if b_tp + b_fn else None
        pA = a_tp / (a_tp + a_fp) if a_tp + a_fp else None
        arec.append(rA); aprec.append(pA); brec.append(rB)
        gains.append((rA - rB) if (rA is not None and rB is not None) else None)
    return {"gain_ci": cint(gains), "recall_A_ci": cint(arec), "precision_A_ci": cint(aprec), "recall_B_ci": cint(brec)}


def main():
    salts = {}
    for ln in open(os.path.join(HERE, "salts2235.txt"), encoding="ascii"):
        t = ln.strip().split(",")
        if len(t) == 2: salts[t[0]] = int(t[1], 16)
    assert salts["start0"] == 0x0000005354415254 and salts["salt227"] == 0x53414c545f323237 and salts["salt228"] == 0x53414c545f323238
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2235.tsv"), encoding="utf-8")))
    assert len(specs) == 500 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100, 128: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(3840, 4340))
    for J, (lo, hi) in BLOCKS.items():
        assert sorted(int(r["table"]) for r in specs if int(r["J"]) == J) == list(range(lo, hi + 1))
    # checkpoints
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2235.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2235CK1" and n == 118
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
    # fresh rows
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2235.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2235D01" and nr == 1500
    rows = []
    for i in range(1500):
        l16, det = struct.unpack_from("<IB", raw, 16 + i * 5)
        sp = specs[i // 3]; J = int(sp["J"]); prod = J * l16
        cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
        rows.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "salt": SALTS[i % 3],
                     "l16": l16, "prod": prod, "det": det, "cls": cls})
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    classes_js = {str(J): {s: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J and r["salt"] == s)) for s in SALTS} for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    deep_P_hist = dict(sorted(collections.Counter(r["det"] for r in deep).items()))
    deep_P_byJ = {str(J): dict(sorted(collections.Counter(r["det"] for r in deep if r["J"] == J).items())) for J in JS}
    gates = ["A", "B", "C"]
    byJ = {str(J): {g: stats([r for r in rows if r["J"] == J], g) for g in gates} for J in JS}
    bySalt = {s: {g: stats([r for r in rows if r["salt"] == s], g) for g in gates} for s in SALTS}
    byJSalt = {str(J): {s: {g: stats([r for r in rows if r["J"] == J and r["salt"] == s], g) for g in gates} for s in SALTS} for J in JS}
    pooled = {g: stats(rows, g) for g in gates}
    # l16 deep-vs-FP ranges and period histograms
    l16_ranges = {}; fp_break = {g: {} for g in gates}
    for J in JS:
        rs = [r for r in rows if r["J"] == J]
        dvals = [r["l16"] for r in rs if r["cls"] == "deep"]
        l16_ranges[str(J)] = {"deep": {"n": len(dvals), "min": min(dvals, default=None), "median": median(dvals), "max": max(dvals, default=None)}}
        for g in gates:
            fps = [r for r in rs if r["cls"] != "deep" and gate_eval(g, r)]
            fp_break[g][str(J)] = {"count": len(fps), "clean": sum(1 for r in fps if r["cls"] == "clean"),
                                   "mild": sum(1 for r in fps if r["cls"] == "mild"),
                                   "l16_min": min((r["l16"] for r in fps), default=None),
                                   "l16_max": max((r["l16"] for r in fps), default=None),
                                   "period_hist": dict(sorted(collections.Counter(r["det"] for r in fps).items()))}
            if g == "A":
                l16_ranges[str(J)]["A_fp"] = {"n": len(fps), "min": min((r["l16"] for r in fps), default=None),
                                              "max": max((r["l16"] for r in fps), default=None)}
            if g == "B":
                l16_ranges[str(J)]["B_fp"] = {"n": len(fps), "min": min((r["l16"] for r in fps), default=None),
                                              "max": max((r["l16"] for r in fps), default=None)}
            if g == "C":
                l16_ranges[str(J)]["C_fp"] = {"n": len(fps), "min": min((r["l16"] for r in fps), default=None),
                                              "max": max((r["l16"] for r in fps), default=None)}
    # threshold sensitivity: one tier varied at a time
    thr_tbl = {}
    for tier, vals, pos in [("J8", (3_900_000, 4_000_000, 4_200_000), 0),
                            ("J16", (2_000_000, 2_100_000, 2_200_000), 1),
                            ("Jge32", (800_000, 1_000_000, 1_200_000), 2)]:
        for v in vals:
            th = list(TH_DEFAULT); th[pos] = v; th = tuple(th)
            Jsel = lambda r: (r["J"] == 8) if tier == "J8" else ((r["J"] == 16) if tier == "J16" else (r["J"] >= 32))
            thr_tbl[tier + "_" + str(v)] = {"threshold": v, "overall": stats(rows, "A", th),
                                            "tier": stats([r for r in rows if Jsel(r)], "A", th)}
    # paired bootstrap CIs
    boot_overall = paired_boot(rows)
    boot_tiers = {"J8": paired_boot([r for r in rows if r["J"] == 8]),
                  "J16": paired_boot([r for r in rows if r["J"] == 16]),
                  "Jge32": paired_boot([r for r in rows if r["J"] >= 32])}
    # data-only synthesis (8 packs, 12,300 rows)
    rawdo = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2235.lzma.b85"), "rb").read()))
    mg, ndo = struct.unpack_from("<8sQ", rawdo, 0); assert mg == b"T2235DO1" and ndo == 12300
    dorows = []; pos = 16
    for _ in range(12300):
        J, l16, det = struct.unpack_from("<HIB", rawdo, pos); pos += 7
        prod = J * l16; cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
        dorows.append({"J": J, "l16": l16, "det": det, "cls": cls})
    assert pos == len(rawdo)
    do_pooled = {g: stats(dorows, g) for g in gates}
    do_byJ = {str(J): {g: stats([r for r in dorows if r["J"] == J], g) for g in gates} for J in sorted(set(r["J"] for r in dorows))}
    do_intervals = {}
    for name, cond in [("J8", lambda r: r["J"] == 8), ("J16", lambda r: r["J"] == 16), ("Jge32", lambda r: r["J"] >= 32)]:
        rs = [r for r in dorows if cond(r)]
        nd = [r["l16"] for r in rs if r["cls"] != "deep" and r["det"] >= 6]
        dv = [r["l16"] for r in rs if r["cls"] == "deep"]
        ndmax = max(nd) if nd else None; dmin = min(dv) if dv else None
        do_intervals[name] = {"nondeep_det6_max": ndmax, "deep_min": dmin,
                              "zero_error_interval": [ndmax + 1, dmin - 1] if (ndmax is not None and dmin is not None) else None}
    def tup(s): return (s["tp"], s["fn"], s["fp"], s["tn"])
    assert tup(do_pooled["C"]) == (1160, 0, 464, 10676) and tup(do_pooled["B"]) == (995, 165, 0, 11140)
    assert tup(do_pooled["A"]) == (1160, 0, 0, 11140)
    assert len(dorows) == 12300 and sum(1 for r in dorows if r["cls"] == "deep") == 1160
    assert do_intervals["J8"] == {"nondeep_det6_max": 3_999_968, "deep_min": 4_566_040, "zero_error_interval": [3_999_969, 4_566_039]}
    assert do_intervals["J16"] == {"nondeep_det6_max": 1_998_739, "deep_min": 2_279_367, "zero_error_interval": [1_998_740, 2_279_366]}
    assert do_intervals["Jge32"] == {"nondeep_det6_max": 12_041, "deep_min": 1_714_225, "zero_error_interval": [12_042, 1_714_224]}
    assert do_byJ["32"]["A"]["recall"] == 1.0 and do_byJ["64"]["A"]["recall"] == 1.0 and do_byJ["128"]["A"]["recall"] == 1.0
    # verdict on fresh gate A
    A_all = pooled["A"]; B_all = pooled["B"]
    A_j8 = byJ["8"]["A"]; A_j16 = byJ["16"]["A"]
    A_jge = stats([r for r in rows if r["J"] >= 32], "A")
    A_prec = A_all["precision"] if A_all["precision"] is not None else 0.0
    A_rec = A_all["recall"] if A_all["recall"] is not None else 0.0
    gain_pp = round((A_rec - (B_all["recall"] or 0.0)) * 100.0, 2)
    gain_ci_pp = [None if x is None else round(x * 100.0, 2) for x in boot_overall["gain_ci"]]
    def R(s): return s["recall"] if s["recall"] is not None else 0.0
    def P(s): return s["precision"] if s["precision"] is not None else 0.0
    support = {
        "A_zero_FP_precision_100": A_all["fp"] == 0 and A_prec == 1.0,
        "A_pooled_recall_ge_98pct": A_rec >= 0.98,
        "A_J8_recall_100pct": A_j8["fn"] == 0 and R(A_j8) == 1.0,
        "A_J16_recall_ge_95pct": R(A_j16) >= 0.95,
        "A_Jge32_recall_ge_98pct": R(A_jge) >= 0.98,
        "recall_gain_over_B_ge_5pp": gain_pp >= 5.0,
        "paired_gain_CI_lower_gt_0": gain_ci_pp[0] is not None and gain_ci_pp[0] > 0.0,
    }
    refute = []
    if A_all["fp"] >= 3: refute.append("A_FP_ge_3")
    if A_prec < 0.97: refute.append("A_precision_lt_97pct")
    if A_rec < 0.95: refute.append("A_pooled_recall_lt_95pct")
    if min(R(A_j8), R(A_j16), R(A_jge)) < 0.90: refute.append("some_tier_recall_lt_90pct")
    if gain_pp < 2.0: refute.append("recall_gain_over_B_lt_2pp")
    verdict = "refutes" if refute else ("supports" if all(support.values()) else "inconclusive")
    summary = {
        "ok": True, "task": "T-2235", "rows": 1500, "specs": 500,
        "checkpoint_checks": checks, "checkpoint_mismatches": mism,
        "classes_by_J": {str(J): [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "deep_total": len(deep), "deep_P_hist": deep_P_hist,
        "gates": {"A": "detP>=6 & tiered l16 (J8>=4M,J16>=2.1M,J>=32>=1M)", "B": "detP>=6 & l16>=4M", "C": "detP>=6"},
        "pooled": {g: compact(pooled[g]) for g in gates},
        "A_byJ": {str(J): compact(byJ[str(J)]["A"]) for J in JS},
        "B_byJ": {str(J): compact(byJ[str(J)]["B"]) for J in JS},
        "C_byJ": {str(J): compact(byJ[str(J)]["C"]) for J in JS},
        "A_Jge32": compact(A_jge),
        "l16_ranges": l16_ranges,
        "threshold_sensitivity": {k: {"overall": compact(v["overall"]), "tier": compact(v["tier"])} for k, v in thr_tbl.items()},
        "paired_bootstrap": {"overall": boot_overall, "gain_pp": gain_pp, "gain_ci_pp": gain_ci_pp,
                             "by_tier_gain_ci_pp": {k: [None if x is None else round(x * 100.0, 2) for x in v["gain_ci"]] for k, v in boot_tiers.items()}},
        "dataonly": {"rows": 12300, "classes": dict(collections.Counter(r["cls"] for r in dorows)),
                     "pooled": {g: compact(do_pooled[g]) for g in gates},
                     "intervals": do_intervals, "all_expected_matched": True},
        "support_flags": support, "refute_reasons": refute, "verdict": verdict,
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2235",
        "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
        "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): list(BLOCKS[J]) for J in JS}, "salts": SALTS, "primary_runs": 1500},
        "engine_validation": {"checks": checks, "mismatches": mism},
        "classes_by_J": {str(J): classes[J] for J in JS}, "classes_by_J_salt": classes_js,
        "deep_period_hist": deep_P_hist, "deep_period_hist_byJ": deep_P_byJ,
        "byJ": byJ, "bySalt": bySalt, "byJ_salt": byJSalt, "pooled": pooled,
        "fp_breakdown": fp_break, "l16_ranges": l16_ranges,
        "threshold_sensitivity": thr_tbl,
        "paired_bootstrap": {"overall": boot_overall, "by_tier": boot_tiers},
        "dataonly": {"rows": 12300, "classes": dict(collections.Counter(r["cls"] for r in dorows)),
                     "pooled": do_pooled, "byJ": do_byJ, "intervals": do_intervals},
        "verdict": {"outcome": verdict, "support_flags": support, "refute_reasons": refute,
                    "rule": "supports if A zero FP/precision100, pooled recall>=98%, J8 recall100%, J16 recall>=95%, J>=32 recall>=98%, recall gain over fixed4M>=5pp with paired bootstrap CI lower>0; refuted if A FP>=3, precision<97%, pooled recall<95%, any tier recall<90%, or gain<2pp"},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2235.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
