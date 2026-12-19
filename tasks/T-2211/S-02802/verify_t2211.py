#!/usr/bin/env python3
"""Stdlib verifier/analyzer for T-2211 (fresh rows only; no peer code).
Recomputes 708/708 checkpoint checks, decodes 1,200 fresh rows (lag2_8m,
lag2_16m, detP), classes, ungated/activity/level+activity gate confusions,
per J/salt and pooled metrics, l8 distributions, period histograms, detP>=5/6/7
comparisons and the pre-stated supports/refutes verdict. Prints compact JSON
(<6 KB) and writes results_t2211.json."""
import base64, collections, csv, json, lzma, math, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32, 64]
SALTS = ["start0", "salt221", "salt222"]
CLEAN = 3_200_000; DEEP = 32_000_000; LEVEL = 2_097_152
BLOCKS = {8: (2640, 2739), 16: (2740, 2839), 32: (2840, 2939), 64: (2940, 3039)}


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def median(v): return pct(v, 0.5)
def r4(x): return None if x is None else round(x, 4)


def norm_gate(name, r, thr=6):
    if r["det"] < thr: return False
    if name == "ungated": return True
    if name == "activity": return r["l16"] > r["l8"]
    if name == "level_activity": return r["l16"] > r["l8"] and (r["J"] > 8 or r["l8"] >= LEVEL)
    raise ValueError(name)


def stats(rows, name, thr=6):
    tp = fn = fp = tn = 0
    for r in rows:
        pos = r["cls"] == "deep"; g = norm_gate(name, r, thr)
        if pos and g: tp += 1
        elif pos and not g: fn += 1
        elif (not pos) and g: fp += 1
        else: tn += 1
    prec = tp / (tp + fp) if (tp + fp) else None
    rec = tp / (tp + fn) if (tp + fn) else None
    fpr = fp / (fp + tn) if (fp + tn) else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn, "recall": r4(rec), "precision": r4(prec), "fp_rate": r4(fpr)}


def main():
    # salts constants check
    salts_txt = {}
    for ln in open(os.path.join(HERE, "salts2211.txt"), encoding="ascii"):
        t = ln.strip().split(",")
        if len(t) == 2: salts_txt[t[0]] = int(t[1], 16)
    assert salts_txt.get("start0") == 0x0000005354415254
    assert salts_txt.get("salt221") == 0x53414c545f323231 and salts_txt.get("salt222") == 0x53414c545f323232

    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2211.tsv"), encoding="utf-8")))
    assert len(specs) == 400 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100}
    tables = sorted(set(int(r["table"]) for r in specs))
    assert tables == list(range(2640, 3040))
    for J, (lo, hi) in BLOCKS.items():
        assert sorted(int(r["table"]) for r in specs if int(r["J"]) == J) == list(range(lo, hi + 1))

    # checkpoint validation
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2211.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2211CK1" and n == 118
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
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2211.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2211D01" and nr == 1200
    rows = []
    for i in range(1200):
        l8, l16, det = struct.unpack_from("<IIB", raw, 16 + i * 9)
        sp = specs[i // 3]; J = int(sp["J"]); prod = J * l16
        cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
        rows.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "salt": SALTS[i % 3],
                     "l8": l8, "l16": l16, "prod": prod, "det": det, "cls": cls})

    # classes and deep histograms
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    classes_js = {str(J): {s: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J and r["salt"] == s)) for s in SALTS} for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    deep_P_hist = dict(sorted(collections.Counter(r["det"] for r in deep).items()))
    deep_P_byJ = {J: dict(sorted(collections.Counter(r["det"] for r in deep if r["J"] == J).items())) for J in JS}

    # gate stats per J, salt, J/salt, pooled groups
    gates = ["ungated", "activity", "level_activity"]
    byJ = {J: {g: stats([r for r in rows if r["J"] == J], g) for g in gates} for J in JS}
    bySalt = {s: {g: stats([r for r in rows if r["salt"] == s], g) for g in gates} for s in SALTS}
    byJSalt = {J: {s: {g: stats([r for r in rows if r["J"] == J and r["salt"] == s], g) for g in gates} for s in SALTS} for J in JS}
    groups = {"J8": [r for r in rows if r["J"] == 8], "Jge16": [r for r in rows if r["J"] >= 16], "overall": rows}
    pooled = {gname: {g: stats(grp, g) for g in gates} for gname, grp in groups.items()}

    # surviving level+activity FP breakdown, dead FPs, period hist, l8 distributions
    fp_break = {}; l8_dist = {}
    dead_gate_fp = 0
    for J in JS:
        rs = [r for r in rows if r["J"] == J]
        fp_rows = [r for r in rs if r["cls"] != "deep" and norm_gate("level_activity", r, 6)]
        dead = [r for r in fp_rows if r["l8"] == r["l16"]]
        dead_gate_fp += len(dead)
        fp_break[str(J)] = {
            "count": len(fp_rows),
            "clean": sum(1 for r in fp_rows if r["cls"] == "clean"),
            "mild": sum(1 for r in fp_rows if r["cls"] == "mild"),
            "dead_l8_eq_l16": len(dead),
            "period_hist": dict(sorted(collections.Counter(r["det"] for r in fp_rows).items())),
            "l8_min": min((r["l8"] for r in fp_rows), default=None),
            "l8_median": median([r["l8"] for r in fp_rows]),
            "l8_max": max((r["l8"] for r in fp_rows), default=None),
        }
        d_vals = [r["l8"] for r in rs if r["cls"] == "deep"]
        f_vals = [r["l8"] for r in fp_rows]
        l8_dist[str(J)] = {
            "deep": {"n": len(d_vals), "min": min(d_vals, default=None), "median": median(d_vals), "max": max(d_vals, default=None)},
            "surviving_fp": {"n": len(f_vals), "min": min(f_vals, default=None), "median": median(f_vals), "max": max(f_vals, default=None)},
        }
    surv_all_fp = [r for r in rows if r["cls"] != "deep" and norm_gate("level_activity", r, 6)]
    surv_all_dead = sum(1 for r in surv_all_fp if r["l8"] == r["l16"])
    surv_rows = [{"idx": r["idx"], "curve": r["curve"], "J": r["J"], "salt": r["salt"], "cls": r["cls"],
                  "det": r["det"], "l8": r["l8"], "l16": r["l16"], "prod": r["prod"]} for r in surv_all_fp]

    # secondary detP thresholds 5/6/7
    secondary = {}
    for t in (5, 6, 7):
        secondary[str(t)] = {
            "J8": {g: stats(groups["J8"], g, t) for g in gates},
            "Jge16": {g: stats(groups["Jge16"], g, t) for g in gates},
            "overall": {g: stats(groups["overall"], g, t) for g in gates},
            "level_activity_byJ": {str(J): stats([r for r in rows if r["J"] == J], "level_activity", t) for J in JS},
        }

    # pre-stated verdict on primary gate level_activity thr=6
    j8 = byJ[8]["level_activity"]; jge = pooled["Jge16"]["level_activity"]; ov = pooled["overall"]["level_activity"]
    j8_prec = j8["precision"] if j8["precision"] is not None else 0.0
    jge_prec = jge["precision"] if jge["precision"] is not None else 0.0
    ov_prec = ov["precision"] if ov["precision"] is not None else 0.0
    j8_rec = j8["recall"] if j8["recall"] is not None else 0.0
    support_flags = {
        "J8_precision_ge_0.95": j8_prec >= 0.95,
        "J8_recall_100pct": (j8["fn"] == 0 and j8["recall"] == 1.0),
        "zero_dead_gate_FP": (dead_gate_fp == 0),
        "Jge16_precision_ge_0.95": jge_prec >= 0.95,
        "overall_precision_ge_0.90": ov_prec >= 0.90,
    }
    refute_reasons = []
    if j8_prec < 0.80: refute_reasons.append("J8_precision_lt_0.80")
    if j8_rec < 0.95: refute_reasons.append("J8_recall_lt_0.95")
    if dead_gate_fp > 0: refute_reasons.append("dead_gate_FP_survives")
    if jge_prec < 0.90: refute_reasons.append("Jge16_precision_lt_0.90")
    if refute_reasons: verdict = "refutes"
    elif all(support_flags.values()): verdict = "supports"
    else: verdict = "inconclusive"

    summary = {
        "ok": True, "task": "T-2211", "rows": 1200, "specs": 400,
        "checkpoint_checks": checks, "checkpoint_mismatches": mism,
        "classes_by_J": {str(J): [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "deep_total": len(deep), "deep_P_hist": deep_P_hist, "deep_P_byJ": {str(J): deep_P_byJ[J] for J in JS},
        "gate_defs": {"ungated": "detP>=6", "activity": "detP>=6 and l16>l8",
                      "level_activity": "detP>=6 and l16>l8 and (J>8 or l8>=2097152)"},
        "pooled_J8_level_activity": j8,
        "pooled_Jge16_level_activity": jge,
        "pooled_overall_level_activity": ov,
        "byJ_level_activity": {str(J): byJ[J]["level_activity"] for J in JS},
        "byJ_activity": {str(J): byJ[J]["activity"] for J in JS},
        "byJ_ungated": {str(J): byJ[J]["ungated"] for J in JS},
        "dead_gate_FP": dead_gate_fp, "surviving_gate_FP_total": len(surv_all_fp),
        "surviving_FP_breakdown": fp_break,
        "l8_dist": l8_dist,
        "secondary_detP_overall_level_activity": {t: secondary[t]["overall"]["level_activity"] for t in ("5", "6", "7")},
        "support_flags": support_flags, "refute_reasons": refute_reasons, "verdict": verdict,
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2211",
        "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
        "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): list(BLOCKS[J]) for J in JS},
                       "salts": SALTS, "primary_runs": 1200},
        "engine_validation": {"checks": checks, "mismatches": mism},
        "classes_by_J": {str(J): classes[J] for J in JS},
        "classes_by_J_salt": classes_js,
        "deep_period_hist": deep_P_hist, "deep_period_hist_byJ": {str(J): deep_P_byJ[J] for J in JS},
        "gates": gates,
        "byJ": {str(J): byJ[J] for J in JS}, "bySalt": bySalt, "byJaSalt": {str(J): byJSalt[J] for J in JS},
        "pooled": pooled, "surviving_FP_breakdown": fp_break, "l8_dist": l8_dist,
        "dead_gate_FP": dead_gate_fp, "surviving_gate_FP_total": len(surv_all_fp), "surviving_dead_total": surv_all_dead,
        "surviving_FP_rows": surv_rows,
        "secondary_detP": secondary,
        "verdict": {"outcome": verdict, "support_flags": support_flags, "refute_reasons": refute_reasons,
                    "rule": "supports if J8 gate precision>=95%, J8 recall 100%, zero dead gate FP, J>=16 gate precision>=95%, overall gate precision>=90%; refuted if J8 precision<80%, J8 recall<95%, any dead gate FP survives, or J>=16 precision<90%"},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2211.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
