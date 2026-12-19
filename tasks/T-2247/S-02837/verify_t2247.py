#!/usr/bin/env python3
"""T-2247 stdlib verifier (fresh G6 rows + data-only 3,300-row synthesis; no peer code).
Recomputes checkpoints, classes, gates A/B/C pure prefix products, comparators
D=T-2222 and E=T-2235, per-J/salt/pooled confusions, dead FPs, l4/l8/l16 product
ranges and cutoff margins, cutoff sensitivity, period/step tables, paired
curve-cluster bootstrap CIs for A/B minus D/E, data-only gap/gate synthesis and
pre-stated supports/refutes verdict. Prints compact JSON (<6 KB)."""
import base64, collections, csv, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32, 64]; SALTS = ["start0", "salt229", "salt230"]
CLEAN = 3_200_000; DEEP = 32_000_000
CUT_A = 1 << 23; CUT_B = 1 << 24
BLOCKS = {8: (5340, 5439), 16: (5440, 5539), 32: (5540, 5639), 64: (5640, 5739)}


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def median(v): return pct(v, 0.5)
def r4(x): return None if x is None else round(x, 4)
def cint(v):
    v = [x for x in v if x is not None]
    if not v: return [None, None]
    return [round(pct(v, 0.025), 4), round(pct(v, 0.975), 4)]


def gate_eval(g, r, cutA=CUT_A, cutB=CUT_B):
    J = r["J"]; l4 = r["l4"]; l8 = r["l8"]; l16 = r["l16"]; det = r["det"]
    if g == "A": return J * l4 >= cutA
    if g == "B": return J * l8 >= cutB
    if g == "C": return J * l4 >= cutA and J * l8 >= cutB
    if g == "D":
        return det >= 6 and l16 > l8 and ((J == 8 and l8 >= (1 << 21)) or (J == 16 and l8 >= 1_000_000) or J >= 32)
    if g == "E":
        return det >= 6 and ((J == 8 and l16 >= 4_000_000) or (J == 16 and l16 >= 2_100_000) or (J >= 32 and l16 >= 1_000_000))
    raise ValueError(g)


def stats(rows, g, cutA=CUT_A, cutB=CUT_B):
    tp = fn = fp = tn = dead = 0
    for r in rows:
        pos = r["cls"] == "deep"; v = gate_eval(g, r, cutA, cutB)
        if pos and v: tp += 1
        elif pos and not v: fn += 1
        elif (not pos) and v:
            fp += 1
            if r["l8"] == r["l16"]: dead += 1
        else: tn += 1
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn, "precision": r4(prec), "recall": r4(rec), "fp_rate": r4(fpr), "dead_fp": dead}


def compact(s): return [s["tp"], s["fn"], s["fp"], s["tn"], s["precision"], s["recall"]]


def paired_boot(rows, g1, g2):
    by1 = [[0, 0, 0] for _ in range(20)]; by2 = [[0, 0, 0] for _ in range(20)]
    for r in rows:
        c = r["curve"]; pos = r["cls"] == "deep"; v1 = gate_eval(g1, r); v2 = gate_eval(g2, r)
        if pos and v1: by1[c][0] += 1
        elif pos and not v1: by1[c][1] += 1
        elif (not pos) and v1: by1[c][2] += 1
        if pos and v2: by2[c][0] += 1
        elif pos and not v2: by2[c][1] += 1
        elif (not pos) and v2: by2[c][2] += 1
    rng = random.Random(20261219); dp = []; dr = []
    for _ in range(2000):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        tp1 = fn1 = fp1 = tp2 = fn2 = fp2 = 0
        for c in range(20):
            m = mult[c]
            if m:
                tp1 += by1[c][0] * m; fn1 += by1[c][1] * m; fp1 += by1[c][2] * m
                tp2 += by2[c][0] * m; fn2 += by2[c][1] * m; fp2 += by2[c][2] * m
        p1 = tp1 / (tp1 + fp1) if tp1 + fp1 else None; p2 = tp2 / (tp2 + fp2) if tp2 + fp2 else None
        r1 = tp1 / (tp1 + fn1) if tp1 + fn1 else None; r2 = tp2 / (tp2 + fn2) if tp2 + fn2 else None
        dp.append(p1 - p2 if (p1 is not None and p2 is not None) else None)
        dr.append(r1 - r2 if (r1 is not None and r2 is not None) else None)
    s1 = stats(rows, g1); s2 = stats(rows, g2)
    return {"precision_diff_point": r4(s1["precision"] - s2["precision"]), "precision_diff_ci": cint(dp),
            "recall_diff_point": r4(s1["recall"] - s2["recall"]), "recall_diff_ci": cint(dr)}


def main():
    salts = {}
    for ln in open(os.path.join(HERE, "salts2247.txt"), encoding="ascii"):
        t = ln.strip().split(",")
        if len(t) == 2: salts[t[0]] = int(t[1], 16)
    assert salts["start0"] == 0x0000005354415254 and salts["salt229"] == 0x53414c545f323239 and salts["salt230"] == 0x53414c545f323330
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2247.tsv"), encoding="utf-8")))
    assert len(specs) == 400 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(5340, 5740))
    for J, (lo, hi) in BLOCKS.items():
        assert sorted(int(r["table"]) for r in specs if int(r["J"]) == J) == list(range(lo, hi + 1))
    # checkpoints
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2247.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2247CK1" and n == 118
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
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2247.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2247D01" and nr == 1200
    rows = []
    for i in range(1200):
        l4, l8, l16, det, step = struct.unpack_from("<IIIBI", raw, 16 + i * 17)
        sp = specs[i // 3]; J = int(sp["J"]); prod = J * l16
        cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
        rows.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "salt": SALTS[i % 3],
                     "l4": l4, "l8": l8, "l16": l16, "det": det, "step": step, "prod": prod, "cls": cls})
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    classes_js = {str(J): {s: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J and r["salt"] == s)) for s in SALTS} for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    gates = ["A", "B", "C", "D", "E"]
    byJ = {str(J): {g: stats([r for r in rows if r["J"] == J], g) for g in gates} for J in JS}
    bySalt = {s: {g: stats([r for r in rows if r["salt"] == s], g) for g in gates} for s in SALTS}
    byJSalt = {str(J): {s: {g: stats([r for r in rows if r["J"] == J and r["salt"] == s], g) for g in gates} for s in SALTS} for J in JS}
    pooled = {g: stats(rows, g) for g in gates}
    # product ranges / margins and period/step tables
    prod_ranges = {}
    for J in JS:
        rs = [r for r in rows if r["J"] == J]
        dp = [r for r in rs if r["cls"] == "deep"]; nd = [r for r in rs if r["cls"] != "deep"]
        rec = {}
        for key in ("l4", "l8", "l16"):
            dv = [r[key] for r in dp]; nv = [r[key] for r in nd]
            rec[key] = {"deep_n": len(dv), "deep_min": min(dv, default=None), "deep_median": median(dv),
                        "deep_max": max(dv, default=None), "nondeep_max": max(nv, default=None)}
        if dp:
            for key, cut in (("l4", CUT_A), ("l8", CUT_B)):
                pdl = [r["J"] * r[key] for r in dp]; pnd = [r["J"] * r[key] for r in nd]
                rec[key + "_product_min_deep"] = min(pdl)
                rec[key + "_product_max_nondec"] = max(pnd, default=None)
                rec[key + "_cut_minus_nondec_max"] = cut - max(pnd) if pnd else None
                rec[key + "_deep_min_minus_cut"] = min(pdl) - cut
        prod_ranges[str(J)] = rec
    period_hist_deep = dict(sorted(collections.Counter(r["det"] for r in deep).items()))
    period_hist_byJ = {str(J): dict(sorted(collections.Counter(r["det"] for r in deep if r["J"] == J).items())) for J in JS}
    fp_break = {g: {} for g in gates}
    for g in gates:
        for J in JS:
            fps = [r for r in rows if r["J"] == J and r["cls"] != "deep" and gate_eval(g, r)]
            fp_break[g][str(J)] = {"count": len(fps), "clean": sum(1 for r in fps if r["cls"] == "clean"),
                                   "mild": sum(1 for r in fps if r["cls"] == "mild"),
                                   "dead_l8_eq_l16": sum(1 for r in fps if r["l8"] == r["l16"]),
                                   "period_hist": dict(sorted(collections.Counter(r["det"] for r in fps).items()))}
    step_stats = {}
    for J in JS:
        ds = [r["step"] for r in rows if r["J"] == J and r["cls"] == "deep" and r["step"] > 0]
        nz = [r["step"] for r in rows if r["J"] == J and r["cls"] != "deep" and r["step"] > 0]
        step_stats[str(J)] = {"deep_step_positive_n": len(ds), "deep_step_min": min(ds, default=None),
                              "deep_step_median": median(ds), "deep_step_max": max(ds, default=None),
                              "nondeep_step_positive_n": len(nz), "nondeep_step_median": median(nz),
                              "deep_det0_count": sum(1 for r in rows if r["J"] == J and r["cls"] == "deep" and r["det"] == 0)}
    # cutoff sensitivity for A/B multiplying cutoffs by 0.9/1.0/1.1
    cut_sens = {}
    for f in (0.9, 1.0, 1.1):
        ca = int(round(CUT_A * f)); cb = int(round(CUT_B * f))
        for g in ("A", "C"):
            s = stats(rows, g, ca, cb)
            cut_sens[g + "_x" + str(f)] = {"cutA": ca, "overall": compact(s),
                                            "byJ_recall": {str(J): stats([r for r in rows if r["J"] == J], g, ca, cb)["recall"] for J in JS}}
        s = stats(rows, "B", ca, cb)
        cut_sens["B_x" + str(f)] = {"cutB": cb, "overall": compact(s),
                                     "byJ_recall": {str(J): stats([r for r in rows if r["J"] == J], "B", ca, cb)["recall"] for J in JS}}
    # paired bootstrap CIs
    boot = {}
    for g1 in ("A", "B"):
        for g2 in ("D", "E"):
            boot[g1 + "_minus_" + g2] = paired_boot(rows, g1, g2)
    # data-only synthesis pack (3,300 rows)
    rawdo = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2247.lzma.b85"), "rb").read()))
    mg, ndo = struct.unpack_from("<8sQ", rawdo, 0); assert mg == b"T2247DO1" and ndo == 3300
    pos = 16; dorows = []; dsizes = [900, 1200, 1200]; names = ["T-2159", "T-2196", "T-2211"]; dco = []
    for ci, cnt in enumerate(dsizes):
        for _ in range(cnt):
            ci_code, J, l4, l8, l16, det, step = struct.unpack_from("<BHIIIBI", rawdo, pos); pos += 20
            assert ci_code == ci
            prod = J * l16; cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
            r = {"cohort": names[ci], "J": J, "l4": l4, "l8": l8, "l16": l16, "det": det, "step": step, "prod": prod, "cls": cls}
            dorows.append(r); dco.append(r)
    assert pos == len(rawdo) and len(dorows) == 3300 and sum(1 for r in dorows if r["cls"] == "deep") == 470
    do2159 = [r for r in dorows if r["cohort"] == "T-2159"]
    doA = stats(do2159, "A"); doB = stats(dorows, "B"); doC = stats(do2159, "C")
    def tup(s): return (s["tp"], s["fn"], s["fp"], s["tn"])
    assert tup(doA) == (152, 0, 0, 748) and tup(doB) == (470, 0, 0, 2830) and tup(doC) == (152, 0, 0, 748)
    gap_l4 = {}
    for J in (8, 16, 32):
        rs = [r for r in do2159 if r["J"] == J]
        nd = [r["l4"] for r in rs if r["cls"] != "deep" and r["det"] >= 6]
        dv = [r["l4"] for r in rs if r["cls"] == "deep"]
        gap_l4[str(J)] = [max(nd) + 1, min(dv) - 1]
    assert gap_l4 == {"8": [999_969, 1_140_401], "16": [361_527, 644_526], "32": [7_979, 435_722]}
    gap_l8 = {}
    for J in JS:
        rs = [r for r in dorows if r["J"] == J]
        nd = [r["l8"] for r in rs if r["cls"] != "deep" and r["det"] >= 6]
        dv = [r["l8"] for r in rs if r["cls"] == "deep"]
        gap_l8[str(J)] = [max(nd) + 1, min(dv) - 1]
    assert gap_l8 == {"8": [1_999_970, 2_280_570], "16": [998_740, 1_264_177], "32": [8_589, 983_714], "64": [2_007, 1_593_679]}
    cut_contain = {"l4_2pow23_over_J": {str(J): ((1 << 23) // J) for J in (8, 16, 32)},
                   "l8_2pow24_over_J": {str(J): ((1 << 24) // J) for J in JS}}
    for J, val in cut_contain["l4_2pow23_over_J"].items():
        assert gap_l4[J][0] <= val <= gap_l4[J][1]
    for J, val in cut_contain["l8_2pow24_over_J"].items():
        assert gap_l8[J][0] <= val <= gap_l8[J][1]
    dmax4 = max(r["J"] * r["l4"] for r in do2159 if r["J"] == 8 and r["cls"] != "deep" and r["det"] >= 6)
    dmax8 = max(r["J"] * r["l8"] for r in dorows if r["J"] == 8 and r["cls"] != "deep" and r["det"] >= 6)
    assert CUT_A - dmax4 == 388_864 and CUT_B - dmax8 == 777_464
    step_do = {}
    for name, arr in zip(names, (do2159, dorows[900:2100], dorows[2100:])):
        nz = [r["step"] for r in arr if r["step"] > 0]
        step_do[name] = {"rows": len(arr), "step_shipped_positive": len(nz), "step_median": median(nz), "step_min": min(nz, default=None), "step_max": max(nz, default=None)}
    do_byJ_B = {str(J): compact(stats([r for r in dorows if r["J"] == J], "B")) for J in JS}
    do_byJ_A2159 = {str(J): compact(stats([r for r in do2159 if r["J"] == J], "A")) for J in (8, 16, 32)}
    dataonly = {"rows": 3300, "deep": 470, "A_T2159": compact(doA), "B_all": compact(doB), "C_T2159": compact(doC),
                "A_T2159_byJ": do_byJ_A2159, "B_all_byJ": do_byJ_B, "gap_l4": gap_l4, "gap_l8": gap_l8,
                "cutoffs_in_gaps": cut_contain, "J8_margins": {"A": CUT_A - dmax4, "B": CUT_B - dmax8},
                "step_stats": step_do, "all_expected_matched": True}
    # verdict checks for A and B
    def evalgate(g):
        s = pooled[g]; jp = byJ
        flags = {
            "pooled_precision_ge_99pct": s["precision"] >= 0.99,
            "pooled_recall_ge_98pct": s["recall"] >= 0.98,
            "total_FP_le_2": s["fp"] <= 2,
            "every_J_recall_ge_90pct": all(byJ[str(J)][g]["recall"] >= 0.90 for J in JS),
            "every_J_precision_ge_95pct": all(byJ[str(J)][g]["precision"] >= 0.95 for J in JS),
        }
        return flags
    flagsA = evalgate("A"); flagsB = evalgate("B")
    supports = all(flagsA.values()) and all(flagsB.values())
    verdict = "supports" if supports else "refutes"
    # compact summary (<6KB)
    summary = {
        "ok": True, "task": "T-2247", "rows": 1200, "specs": 400,
        "checkpoint_checks": checks, "checkpoint_mismatches": mism,
        "classes_by_J": {str(J): [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "deep_total": len(deep), "deep_P_hist": period_hist_deep,
        "gates": {"A": "J*l4>=2^23 (pure prefix, no l16/detP)", "B": "J*l8>=2^24 (pure prefix)",
                  "C": "A and B", "D": "T-2222 l8 activity+levels, detP>=6", "E": "T-2235 tiered l16 magnitude, detP>=6"},
        "pooled": {g: compact(pooled[g]) for g in gates},
        "A_byJ": {str(J): compact(byJ[str(J)]["A"]) for J in JS},
        "B_byJ": {str(J): compact(byJ[str(J)]["B"]) for J in JS},
        "C_byJ": {str(J): compact(byJ[str(J)]["C"]) for J in JS},
        "D_byJ": {str(J): compact(byJ[str(J)]["D"]) for J in JS},
        "E_byJ": {str(J): compact(byJ[str(J)]["E"]) for J in JS},
        "dead_FP_by_gate": {g: sum(fp_break[g][str(J)]["dead_l8_eq_l16"] for J in JS) for g in gates},
        "cutoff_sensitivity": cut_sens,
        "period_hist_byJ": period_hist_byJ,
        "paired_bootstrap": boot,
        "dataonly": {k: v for k, v in dataonly.items() if k not in ("step_stats", "cutoffs_in_gaps")},
        "A_flags": flagsA, "B_flags": flagsB, "verdict": verdict,
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2247",
        "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
        "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): list(BLOCKS[J]) for J in JS}, "salts": SALTS, "primary_runs": 1200},
        "engine_validation": {"checks": checks, "mismatches": mism},
        "classes_by_J": {str(J): classes[J] for J in JS}, "classes_by_J_salt": classes_js,
        "byJ": byJ, "bySalt": bySalt, "byJ_salt": byJSalt, "pooled": pooled,
        "fp_breakdown": fp_break, "product_ranges_byJ": prod_ranges,
        "period_hist_deep": period_hist_deep, "period_hist_byJ": period_hist_byJ,
        "step_stats_byJ": step_stats, "cutoff_sensitivity": cut_sens,
        "paired_bootstrap": boot, "dataonly": dataonly,
        "verdict": {"outcome": verdict, "supports": supports, "A_flags": flagsA, "B_flags": flagsB,
                    "rule": "supports iff each of A and B has pooled precision>=99%, pooled recall>=98%, total FP<=2, every J recall>=90%, every J precision>=95%; otherwise refutes"},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2247.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
