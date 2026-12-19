#!/usr/bin/env python3
"""Stdlib verifier for T-2222 (fresh + data-only synthesis; no peer code).
Recomputes checkpoints, classes, gates A (tiered level+activity), B (T-2211),
C (activity only), D (magnitude 4M), per-J/salt/pooled confusions, dead FPs,
l8 distributions, period histograms, J16 threshold sensitivity, cluster
bootstrap CIs, data-only synthesis from T-2159+T-2196+T-2211 rows, and verdict.
Prints compact JSON (<6 KB); writes results_t2222.json."""
import base64, collections, csv, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32, 64]; SALTS = ["start0", "salt225", "salt226"]
CLEAN = 3_200_000; DEEP = 32_000_000; MAG = 4_000_000
L8_J8 = 2_097_152; L8_J16 = 1_000_000
BLOCKS = {8: (3440, 3539), 16: (3540, 3639), 32: (3640, 3739), 64: (3740, 3839)}
DO_COHORTS = [("T-2159", 900), ("T-2196", 1200), ("T-2211", 1200)]


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def cint(v):
    v = [x for x in v if x is not None]
    if not v: return [None, None]
    return [round(pct(v, 0.025), 4), round(pct(v, 0.975), 4)]


def raw2(x): return None if x is None else round(x, 4)


def ge(g, r, j16thr=L8_J16):
    if r["det"] < 6: return False
    if g == "D": return r["l16"] >= MAG
    if g == "C": return r["l16"] > r["l8"]
    if g == "B": return r["l16"] > r["l8"] and (r["J"] > 8 or r["l8"] >= L8_J8)
    if g == "A":
        if r["l16"] <= r["l8"]: return False
        if r["J"] == 8: return r["l8"] >= L8_J8
        if r["J"] == 16: return r["l8"] >= j16thr
        return True
    raise ValueError(g)


def stats(rows, g, j16thr=L8_J16):
    tp = fn = fp = tn = 0; dead = 0
    for r in rows:
        pos = r["cls"] == "deep"; v = ge(g, r, j16thr)
        if pos and v: tp += 1
        elif pos and not v: fn += 1
        elif (not pos) and v:
            fp += 1
            if r["l8"] == r["l16"]: dead += 1
        else: tn += 1
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn, "recall": raw2(rec), "precision": raw2(prec), "fp_rate": raw2(fpr), "dead_fp": dead}


def mk(J, l8, l16, det, curve=None, salt=None, idx=None):
    prod = J * l16
    cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
    r = {"J": J, "l8": l8, "l16": l16, "det": det, "prod": prod, "cls": cls}
    if curve is not None: r["curve"] = curve
    if salt is not None: r["salt"] = salt
    if idx is not None: r["idx"] = idx
    return r


def ci_for(rows, g, subset=None, j16thr=L8_J16):
    if subset is not None: rows = [r for r in rows if subset(r)]
    byc = [[0, 0, 0, 0] for _ in range(20)]
    for r in rows:
        pos = r["cls"] == "deep"; v = ge(g, r, j16thr)
        idx = 0 if (pos and v) else 1 if (pos and not v) else 2 if (not pos and v) else 3
        byc[r["curve"]][idx] += 1
    rng = random.Random(20261219); ps = []; rs = []
    for _ in range(2000):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        tp = fn = fp = 0
        for c in range(20):
            m = mult[c]
            if m:
                a = byc[c]; tp += a[0] * m; fn += a[1] * m; fp += a[2] * m
        ps.append(tp / (tp + fp) if tp + fp else None)
        rs.append(tp / (tp + fn) if tp + fn else None)
    return {"precision_ci": cint(ps), "recall_ci": cint(rs)}


def main():
    salts = {}
    for ln in open(os.path.join(HERE, "salts2222.txt"), encoding="ascii"):
        t = ln.strip().split(",")
        if len(t) == 2: salts[t[0]] = int(t[1], 16)
    assert salts["start0"] == 0x0000005354415254 and salts["salt225"] == 0x53414c545f323235 and salts["salt226"] == 0x53414c545f323236
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2222.tsv"), encoding="utf-8")))
    assert len(specs) == 400 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(3440, 3840))
    for J, (lo, hi) in BLOCKS.items():
        assert sorted(int(r["table"]) for r in specs if int(r["J"]) == J) == list(range(lo, hi + 1))
    # checkpoints
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2222.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2222CK1" and n == 118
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
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2222.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2222D01" and nr == 1200
    rows = []
    for i in range(1200):
        l8, l16, det = struct.unpack_from("<IIB", raw, 16 + i * 9)
        sp = specs[i // 3]
        rows.append(mk(int(sp["J"]), l8, l16, det, int(sp["curve"]), SALTS[i % 3], int(sp["idx"])))
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    classes_js = {str(J): {s: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J and r["salt"] == s)) for s in SALTS} for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    deep_P_hist = dict(sorted(collections.Counter(r["det"] for r in deep).items()))
    deep_P_byJ = {str(J): dict(sorted(collections.Counter(r["det"] for r in deep if r["J"] == J).items())) for J in JS}
    gates = ["A", "B", "C", "D"]
    byJ = {str(J): {g: stats([r for r in rows if r["J"] == J], g) for g in gates} for J in JS}
    bySalt = {s: {g: stats([r for r in rows if r["salt"] == s], g) for g in gates} for s in SALTS}
    byJSalt = {str(J): {s: {g: stats([r for r in rows if r["J"] == J and r["salt"] == s], g) for g in gates} for s in SALTS} for J in JS}
    pooled = {g: stats(rows, g) for g in gates}
    fp_break = {g: {} for g in gates}; dead_by_gate = {}
    l8_dist = {}
    for g in gates:
        dead_tot = 0
        for J in JS:
            rs = [r for r in rows if r["J"] == J]
            fps = [r for r in rs if r["cls"] != "deep" and ge(g, r)]
            dead = sum(1 for r in fps if r["l8"] == r["l16"]); dead_tot += dead
            fp_break[g][str(J)] = {"count": len(fps), "clean": sum(1 for r in fps if r["cls"] == "clean"),
                                   "mild": sum(1 for r in fps if r["cls"] == "mild"), "dead": dead,
                                   "period_hist": dict(sorted(collections.Counter(r["det"] for r in fps).items())),
                                   "l8_min": min((r["l8"] for r in fps), default=None),
                                   "l8_median": pct([r["l8"] for r in fps], 0.5),
                                   "l8_max": max((r["l8"] for r in fps), default=None)}
            if g == "A":
                dvals = [r["l8"] for r in rs if r["cls"] == "deep"]
                l8_dist[str(J)] = {"deep": {"n": len(dvals), "min": min(dvals, default=None), "median": pct(dvals, 0.5), "max": max(dvals, default=None)},
                                   "surviving_fp": {"n": len(fps), "min": min((r["l8"] for r in fps), default=None),
                                                    "median": pct([r["l8"] for r in fps], 0.5), "max": max((r["l8"] for r in fps), default=None)}}
        dead_by_gate[g] = dead_tot
    # J16 threshold sensitivity 0.9/1.0/1.1M (J8 tier fixed 2^21, J>=32 none)
    thr_tbl = {}
    for thr in (900_000, 1_000_000, 1_100_000):
        thr_tbl[str(thr)] = {"J8": stats([r for r in rows if r["J"] == 8], "A", thr),
                             "J16": stats([r for r in rows if r["J"] == 16], "A", thr),
                             "overall": stats(rows, "A", thr)}
    # bootstrap CIs
    cis = {
        "A_overall": ci_for(rows, "A"), "A_J8": ci_for(rows, "A", lambda r: r["J"] == 8),
        "A_J16": ci_for(rows, "A", lambda r: r["J"] == 16),
        "B_overall": ci_for(rows, "B"), "C_overall": ci_for(rows, "C"), "D_overall": ci_for(rows, "D"),
    }
    # data-only synthesis
    rawdo = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2222.lzma.b85"), "rb").read()))
    mg, ndo = struct.unpack_from("<8sQ", rawdo, 0); assert mg == b"T2222DO1" and ndo == 3300
    pos = 16; cohorts = {}
    for name, cnt in DO_COHORTS:
        arr = []
        for _ in range(cnt):
            J, l8, l16, det = struct.unpack_from("<HIIB", rawdo, pos); pos += 11
            arr.append(mk(J, l8, l16, det))
        cohorts[name] = arr
    assert pos == len(rawdo)
    dorows = cohorts["T-2159"] + cohorts["T-2196"] + cohorts["T-2211"]
    do_pooled = {g: stats(dorows, g) for g in gates}
    do_byJ = {str(J): {g: stats([r for r in dorows if r["J"] == J], g) for g in gates} for J in JS}
    do_B_fp = [r for r in dorows if r["cls"] != "deep" and ge("B", r)]
    do_C_J8_fp = [r for r in dorows if r["J"] == 8 and r["cls"] != "deep" and ge("C", r)]
    do_j16_deep = [r for r in dorows if r["J"] == 16 and r["cls"] == "deep"]
    do_j8_deep = [r for r in dorows if r["J"] == 8 and r["cls"] == "deep"]
    do_thr = {}
    for thr in (900_000, 1_000_000, 1_100_000):
        do_thr[str(thr)] = {"J16": stats([r for r in dorows if r["J"] == 16], "A", thr),
                            "overall": stats(dorows, "A", thr)}
    def tup(s): return (s["tp"], s["fn"], s["fp"], s["tn"])
    assert tup(do_pooled["B"]) == (470, 0, 6, 2824) and tup(do_pooled["A"]) == (470, 0, 0, 2830)
    assert tup(do_pooled["D"]) == (394, 76, 0, 2830)
    assert len(do_B_fp) == 6 and all(r["J"] == 16 and r["cls"] == "mild" for r in do_B_fp)
    do_B_fp_det = {str(k): v for k, v in sorted(collections.Counter(r["det"] for r in do_B_fp).items())}
    assert min(r["l8"] for r in do_B_fp) == 702_285 and max(r["l8"] for r in do_B_fp) == 998_739
    assert min(r["l8"] for r in do_j8_deep) == 2_280_571 and min(r["l8"] for r in do_j16_deep) == 1_264_178
    assert max(r["l8"] for r in do_C_J8_fp) == 1_999_969
    assert tup(do_thr["1000000"]["J16"]) == (162, 0, 0, 738) and tup(do_thr["900000"]["J16"]) == (162, 0, 3, 735)
    dataonly = {
        "rows": 3300, "cohorts": {k: len(v) for k, v in cohorts.items()}, "classes": dict(collections.Counter(r["cls"] for r in dorows)),
        "A": do_pooled["A"], "B": do_pooled["B"], "C": do_pooled["C"], "D": do_pooled["D"],
        "B_FP_count": len(do_B_fp), "B_FP_all_J16_mild": True, "B_FP_det_hist": do_B_fp_det,
        "B_FP_l8_range": [min(r["l8"] for r in do_B_fp), max(r["l8"] for r in do_B_fp)],
        "J8_deep_l8_min": min(r["l8"] for r in do_j8_deep), "J16_deep_l8_min": min(r["l8"] for r in do_j16_deep),
        "J8_C_FP_l8_max": max(r["l8"] for r in do_C_J8_fp),
        "threshold_J16": {t: tup(do_thr[t]["J16"]) for t in ("900000", "1000000", "1100000")},
        "all_expected_matched": True,
    }
    # primary verdict on fresh tiered gate A
    A_all = pooled["A"]; A_j8 = byJ["8"]["A"]; A_j16 = byJ["16"]["A"]
    def P(s): return s["precision"] if s["precision"] is not None else 0.0
    def R(s): return s["recall"] if s["recall"] is not None else 0.0
    support = {
        "A_J8_precision_100": P(A_j8) == 1.0, "A_J8_recall_100": A_j8["fn"] == 0 and R(A_j8) == 1.0,
        "A_J16_precision_100": P(A_j16) == 1.0, "A_J16_recall_100": A_j16["fn"] == 0 and R(A_j16) == 1.0,
        "A_zero_dead_FP": dead_by_gate["A"] == 0,
        "A_pooled_precision_ge_99": P(A_all) >= 0.99, "A_pooled_recall_ge_99": R(A_all) >= 0.99,
    }
    fp_j8j16 = A_j8["fp"] + A_j16["fp"]
    refute = []
    if fp_j8j16 >= 2: refute.append("A_FP_J8_J16_ge_2")
    if A_all["fn"] > 2: refute.append("A_pooled_FN_gt_2")
    if P(A_j8) < 0.95: refute.append("A_J8_precision_lt_95pct")
    if P(A_j16) < 0.95: refute.append("A_J16_precision_lt_95pct")
    if R(A_j8) < 0.95: refute.append("A_J8_recall_lt_95pct")
    if R(A_j16) < 0.95: refute.append("A_J16_recall_lt_95pct")
    if dead_by_gate["A"] > 0: refute.append("A_dead_FP_survives")
    verdict = "refutes" if refute else ("supports" if all(support.values()) else "inconclusive")
    # J16 gap replication check on fresh data: compare B FP l8 distribution and J16 deep l8 min
    B_j16_fp = [r["l8"] for r in rows if r["J"] == 16 and r["cls"] != "deep" and ge("B", r)]
    A_j16_deep = [r["l8"] for r in rows if r["J"] == 16 and r["cls"] == "deep"]
    gap = {"B_J16_FP_count": len(B_j16_fp), "B_J16_FP_l8": sorted(B_j16_fp),
           "A_J16_deep_l8_min": min(A_j16_deep, default=None),
           "B_J16_FP_max_lt_deep_min": (max(B_j16_fp) < min(A_j16_deep)) if B_j16_fp and A_j16_deep else None}
    def compact(s): return [s["tp"], s["fn"], s["fp"], s["tn"], s["precision"], s["recall"]]
    summary = {
        "ok": True, "task": "T-2222", "rows": 1200, "specs": 400,
        "checkpoint_checks": checks, "checkpoint_mismatches": mism,
        "classes_by_J": {str(J): [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "deep_total": len(deep), "deep_P_hist": deep_P_hist,
        "gates": {"A": "tiered level+activity (J8 l8>=2^21, J16 l8>=1e6, J>=32 none)",
                  "B": "T-2211 level+activity (J8 l8>=2^21, J>8 no level)", "C": "activity l16>l8", "D": "magnitude l16>=4e6"},
        "pooled": {g: compact(pooled[g]) for g in gates},
        "A_byJ": {str(J): compact(byJ[str(J)]["A"]) for J in JS},
        "A_J8": compact(A_j8), "A_J16": compact(A_j16),
        "B_byJ": {str(J): compact(byJ[str(J)]["B"]) for J in JS},
        "C_byJ": {str(J): compact(byJ[str(J)]["C"]) for J in JS},
        "D_byJ": {str(J): compact(byJ[str(J)]["D"]) for J in JS},
        "dead_FP_by_gate": dead_by_gate,
        "A_FP_breakdown": fp_break["A"],
        "l8_dist_A": l8_dist,
        "threshold_J16": {t: compact(thr_tbl[t]["J16"]) for t in ("900000", "1000000", "1100000")},
        "threshold_overall": {t: compact(thr_tbl[t]["overall"]) for t in ("900000", "1000000", "1100000")},
        "CIs": cis,
        "J16_gap_fresh": gap,
        "dataonly": dataonly,
        "support_flags": support, "refute_reasons": refute, "verdict": verdict,
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2222",
        "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
        "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): list(BLOCKS[J]) for J in JS}, "salts": SALTS, "primary_runs": 1200},
        "engine_validation": {"checks": checks, "mismatches": mism},
        "classes_by_J": {str(J): classes[J] for J in JS}, "classes_by_J_salt": classes_js,
        "deep_period_hist": deep_P_hist, "deep_period_hist_byJ": deep_P_byJ,
        "byJ": byJ, "bySalt": bySalt, "byJ_salt": byJSalt, "pooled": pooled,
        "fp_breakdown": fp_break, "dead_FP_by_gate": dead_by_gate, "l8_dist_A": l8_dist,
        "threshold_J16": thr_tbl, "CIs": cis, "J16_gap_fresh": gap,
        "dataonly": dataonly, "dataonly_byJ": do_byJ,
        "verdict": {"outcome": verdict, "support_flags": support, "refute_reasons": refute,
                    "rule": "supports if A has J8/J16 precision 100% and recall 100%, zero dead FP, pooled precision/recall>=99%; refuted if A has >=2 FP in J8+J16, >2 deep FN pooled, J8/J16 precision<95%, J8/J16 recall<95%, or any dead gate FP"},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2222.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
