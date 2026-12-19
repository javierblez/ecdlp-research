#!/usr/bin/env python3
"""Stdlib verifier for T-2215 (no peer code executed).
Reads specs2215.tsv, salts2215.txt, rows2215.lzma.b85, rows_checkpoints_2215.lzma.b85,
t2037_s0_checkpoints.csv and rows_dataonly_2215.lzma.b85.
Recomputes checkpoints, fresh classes/gates A/B/C/D confusions, threshold sensitivity,
curve-cluster bootstrap CIs (2000 reps seed 20261219), dead-FP counts, period histograms,
data-only validation from six shipped row cohorts, and pre-stated verdict.
Prints compact JSON <6 KB and writes results_t2215.json."""
import base64, collections, csv, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
JS = [8, 16, 32, 64]; SALTS = ["start0", "salt223", "salt224"]
CLEAN = 3_200_000; DEEP = 32_000_000; MAG = 4_000_000; L8THR = 2_097_152
BLOCKS = {8: (3040, 3139), 16: (3140, 3239), 32: (3240, 3339), 64: (3340, 3439)}
COHORTS = [("T-2147", 1500), ("T-2159", 900), ("T-2164", 1500), ("T-2187", 1200), ("T-2196", 1200), ("T-2186", 2400)]
THRS = [3_000_000, 3_500_000, 4_000_000, 4_500_000, 5_000_000]


def pct(v, q):
    if not v: return None
    v = sorted(v); h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def cint(v):
    v = [x for x in v if x is not None]
    if not v: return [None, None]
    return [round(pct(v, 0.025), 4), round(pct(v, 0.975), 4)]


def raw2(x): return None if x is None else round(x, 4)


def gate_eval(g, r, mag=MAG):
    det = r["det"]; l8 = r["l8"]; l16 = r["l16"]; J = r["J"]
    if g == "A": return det >= 6 and l16 >= mag
    if g == "B": return det >= 6
    if g == "C": return det >= 6 and l16 > l8
    if g == "D": return det >= 6 and l8 >= L8THR
    raise ValueError(g)


def stats(rows, g, mag=MAG):
    tp = fn = fp = tn = 0
    for r in rows:
        pos = r["cls"] == "deep"; v = gate_eval(g, r, mag)
        if pos and v: tp += 1
        elif pos and not v: fn += 1
        elif (not pos) and v: fp += 1
        else: tn += 1
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn, "recall": raw2(rec), "precision": raw2(prec), "fp_rate": raw2(fpr)}


def mk(J, l8, l16, det):
    prod = J * l16
    cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
    return {"J": J, "l8": l8, "l16": l16, "det": det, "prod": prod, "cls": cls}


def ci_for(rows, g, subset=None):
    """Curve-cluster bootstrap 95% CI for precision and recall (2000 reps)."""
    if subset is not None: rows = [r for r in rows if subset(r)]
    byc = [[0, 0, 0, 0] for _ in range(20)]
    for r in rows:
        pos = r["cls"] == "deep"; v = gate_eval(g, r)
        idx = 0 if (pos and v) else 1 if (pos and not v) else 2 if (not pos and v) else 3
        byc[r["curve"]][idx] += 1
    rng = random.Random(20261219); precs = []; recs = []
    for _ in range(2000):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        tp = fn = fp = 0
        for c in range(20):
            m = mult[c]
            if m:
                a = byc[c]; tp += a[0] * m; fn += a[1] * m; fp += a[2] * m
        precs.append(tp / (tp + fp) if tp + fp else None)
        recs.append(tp / (tp + fn) if tp + fn else None)
    return {"precision_ci": cint(precs), "recall_ci": cint(recs)}


def main():
    # salts check
    salts = {}
    for ln in open(os.path.join(HERE, "salts2215.txt"), encoding="ascii"):
        t = ln.strip().split(",")
        if len(t) == 2: salts[t[0]] = int(t[1], 16)
    assert salts["start0"] == 0x0000005354415254 and salts["salt223"] == 0x53414c545f323233 and salts["salt224"] == 0x53414c545f323234
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2215.tsv"), encoding="utf-8")))
    assert len(specs) == 400 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(3040, 3440))
    for J, (lo, hi) in BLOCKS.items():
        assert sorted(int(r["table"]) for r in specs if int(r["J"]) == J) == list(range(lo, hi + 1))
    # checkpoints
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2215.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2215CK1" and n == 118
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
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2215.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2215D01" and nr == 1200
    rows = []
    for i in range(1200):
        l8, l16, det = struct.unpack_from("<IIB", raw, 16 + i * 9)
        sp = specs[i // 3]; r = mk(int(sp["J"]), l8, l16, det)
        r["idx"] = int(sp["idx"]); r["curve"] = int(sp["curve"]); r["salt"] = SALTS[i % 3]
        rows.append(r)
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    classes_js = {str(J): {s: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J and r["salt"] == s)) for s in SALTS} for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    deep_P_hist = dict(sorted(collections.Counter(r["det"] for r in deep).items()))
    deep_P_byJ = {str(J): dict(sorted(collections.Counter(r["det"] for r in deep if r["J"] == J).items())) for J in JS}
    gates = ["A", "B", "C", "D"]
    byJ = {str(J): {g: stats([r for r in rows if r["J"] == J], g) for g in gates} for J in JS}
    bySalt = {s: {g: stats([r for r in rows if r["salt"] == s], g) for g in gates} for s in SALTS}
    byJSalt = {str(J): {s: {g: stats([r for r in rows if r["J"] == J and r["salt"] == s], g) for g in gates} for s in SALTS} for J in JS}
    groups = {"J8": [r for r in rows if r["J"] == 8], "Jge16": [r for r in rows if r["J"] >= 16], "overall": rows}
    pooled = {gn: {g: stats(grp, g) for g in gates} for gn, grp in groups.items()}
    # dead FPs and breakdown per gate/J
    fp_break = {g: {} for g in gates}; dead_by_gate = {}
    for g in gates:
        dead_total = 0
        for J in JS:
            rs = [r for r in rows if r["J"] == J]
            fp_rows = [r for r in rs if r["cls"] != "deep" and gate_eval(g, r)]
            dead = sum(1 for r in fp_rows if r["l8"] == r["l16"]); dead_total += dead
            fp_break[g][str(J)] = {"count": len(fp_rows), "clean": sum(1 for r in fp_rows if r["cls"] == "clean"),
                                   "mild": sum(1 for r in fp_rows if r["cls"] == "mild"), "dead": dead,
                                   "period_hist": dict(sorted(collections.Counter(r["det"] for r in fp_rows).items())),
                                   "l8_min": min((r["l8"] for r in fp_rows), default=None),
                                   "l8_median": pct([r["l8"] for r in fp_rows], 0.5),
                                   "l8_max": max((r["l8"] for r in fp_rows), default=None)}
        dead_by_gate[g] = dead_total
    surviving_A = [r for r in rows if r["cls"] != "deep" and gate_eval("A", r)]
    # threshold sensitivity for magnitude gate (detP>=6 and l16>=thr)
    thr_tbl = {}
    for thr in THRS:
        thr_tbl[str(thr)] = {"overall": stats(rows, "A", thr), "J8": stats(groups["J8"], "A", thr),
                             "Jge16": stats(groups["Jge16"], "A", thr),
                             "byJ": {str(J): stats([r for r in rows if r["J"] == J], "A", thr) for J in JS}}
    # bootstrap CIs
    cis = {
        "A_overall": ci_for(rows, "A"), "A_J8_recall": ci_for(rows, "A", lambda r: r["J"] == 8),
        "A_Jge16_precision": ci_for(rows, "A", lambda r: r["J"] >= 16),
        "B_overall": ci_for(rows, "B"), "C_overall": ci_for(rows, "C"), "D_overall": ci_for(rows, "D"),
    }
    # data-only validation
    rawdo = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2215.lzma.b85"), "rb").read()))
    mg, ndo = struct.unpack_from("<8sQ", rawdo, 0); assert mg == b"T2215DO1" and ndo == 8700
    cohorts = {}; pos = 16
    for name, cnt in COHORTS:
        arr = []
        for _ in range(cnt):
            J, l8, l16, det = struct.unpack_from("<HIIB", rawdo, pos); pos += 11
            arr.append(mk(J, l8, l16, det))
        cohorts[name] = arr
    assert pos == len(rawdo)
    der = cohorts["T-2147"] + cohorts["T-2159"] + cohorts["T-2164"]
    val = cohorts["T-2187"] + cohorts["T-2196"] + cohorts["T-2186"]
    sub2100 = cohorts["T-2159"] + cohorts["T-2196"]
    t2196_j8 = [r for r in cohorts["T-2196"] if r["J"] == 8]
    act_mag = lambda rs: sum(1 for r in rs if r["cls"] == "deep" and r["det"] >= 6 and r["l16"] > r["l8"] and r["l16"] >= MAG)
    def st(rs, g, mag=MAG):
        return stats(rs, g, mag)
    val_byJ = {str(J): st([r for r in val if r["J"] == J], "A") for J in sorted(set(r["J"] for r in val))}
    der_mag = st(der, "A"); der_ung = st(der, "B"); val_mag = st(val, "A")
    sub_mag = st(sub2100, "A"); sub_l8 = st(sub2100, "D"); sub_act = st(sub2100, "C")
    t96j8_mag = st(t2196_j8, "A"); t96j8_act = st(t2196_j8, "C")
    # checks against pre-stated data-only numbers
    def tup(s): return (s["tp"], s["fn"], s["fp"], s["tn"])
    assert tup(der_mag) == (250, 52, 0, 3598) and tup(der_ung) == (302, 0, 122, 3476)
    assert tup(val_mag) == (484, 64, 0, 4252)
    assert [val_byJ[str(J)]["recall"] for J in (8, 16, 32, 64, 128)] == [1.0, 0.6935, 0.8995, 0.9636, 1.0]
    assert tup(sub_mag) == (258, 49, 0, 1793) and tup(sub_l8) == (252, 55, 0, 1793)
    assert act_mag(sub2100) == sub_mag["tp"]
    assert tup(t96j8_mag) == (46, 0, 0, 254) and tup(t96j8_act) == (46, 0, 40, 214)
    nondeg_l16_max_der = max((r["l16"] for r in der if r["det"] >= 6 and r["cls"] != "deep"), default=None)
    assert nondeg_l16_max_der == 3_999_968
    dataonly = {
        "derivation_A": der_mag, "derivation_B_ungated": der_ung, "derivation_nondeep_det6_l16_max": nondeg_l16_max_der,
        "validation_A": val_mag, "validation_A_byJ": val_byJ,
        "subset2100_A": sub_mag, "subset2100_D_l8level": sub_l8, "subset2100_activity": sub_act,
        "T2196_J8_A": t96j8_mag, "T2196_J8_activity": t96j8_act,
    }
    # pre-stated verdict for fresh gate A
    A_all = pooled["overall"]["A"]; A_j8 = pooled["J8"]["A"]; A_jge = pooled["Jge16"]["A"]
    A_prec = A_all["precision"] if A_all["precision"] is not None else 0.0
    A_rec = A_all["recall"] if A_all["recall"] is not None else 0.0
    A_j8rec = A_j8["recall"] if A_j8["recall"] is not None else 0.0
    A_jgeprec = A_jge["precision"] if A_jge["precision"] is not None else 0.0
    support = {
        "A_zero_FP_precision100": (A_all["fp"] == 0 and A_prec == 1.0),
        "A_pooled_recall_ge_75pct": A_rec >= 0.75,
        "A_J8_recall_ge_90pct": A_j8rec >= 0.90,
        "A_Jge16_precision_ge_95pct": A_jgeprec >= 0.95,
        "A_zero_dead_FP": dead_by_gate["A"] == 0,
    }
    refute = []
    if A_all["fp"] >= 3: refute.append("A_FP_ge_3")
    if A_prec < 0.85: refute.append("A_precision_lt_85pct")
    if A_rec < 0.60: refute.append("A_pooled_recall_lt_60pct")
    if A_j8rec < 0.75: refute.append("A_J8_recall_lt_75pct")
    if dead_by_gate["A"] > 0: refute.append("A_dead_FP_survives")
    verdict = "refutes" if refute else ("supports" if all(support.values()) else "inconclusive")
    summary = {
        "ok": True, "task": "T-2215", "rows": 1200, "specs": 400,
        "checkpoint_checks": checks, "checkpoint_mismatches": mism,
        "classes_by_J": {str(J): [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "deep_total": len(deep), "deep_P_hist": deep_P_hist,
        "gates": {"A": "detP>=6 & l16>=4e6", "B": "detP>=6", "C": "detP>=6 & l16>l8", "D": "detP>=6 & l8>=2^21"},
        "pooled_overall": {g: pooled["overall"][g] for g in gates},
        "pooled_J8_A": A_j8, "pooled_Jge16_A": A_jge,
        "byJ_A": {J: byJ[str(J)]["A"] for J in JS},
        "dead_FP_by_gate": dead_by_gate,
        "surviving_A_FP_total": len(surviving_A),
        "surviving_A_FP_breakdown": fp_break["A"],
        "CIs": cis,
        "threshold_sensitivity_overall": {str(t): thr_tbl[str(t)]["overall"] for t in THRS},
        "dataonly": {k: v for k, v in dataonly.items() if k != "subset2100_activity"},
        "dataonly_match": True,
        "support_flags": support, "refute_reasons": refute, "verdict": verdict,
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2215",
        "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
        "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): list(BLOCKS[J]) for J in JS},
                       "salts": SALTS, "primary_runs": 1200},
        "engine_validation": {"checks": checks, "mismatches": mism},
        "classes_by_J": {str(J): classes[J] for J in JS}, "classes_by_J_salt": classes_js,
        "deep_period_hist": deep_P_hist, "deep_period_hist_byJ": deep_P_byJ,
        "byJ": byJ, "bySalt": bySalt, "byJaSalt": byJSalt, "pooled": pooled,
        "fp_breakdown": fp_break, "dead_FP_by_gate": dead_by_gate, "surviving_A_FP_total": len(surviving_A),
        "CIs": cis, "threshold_sensitivity": thr_tbl,
        "dataonly": dataonly, "dataonly_cohort_rows": {k: len(v) for k, v in cohorts.items()},
        "verdict": {"outcome": verdict, "support_flags": support, "refute_reasons": refute,
                    "rule": "supports if gate A zero FP/precision100, pooled recall>=75%, J8 recall>=90%, J>=16 precision>=95%, zero dead FP; refuted if >=3 FP, precision<85%, pooled recall<60%, J8 recall<75%, or any dead FP"},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2215.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
