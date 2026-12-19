#!/usr/bin/env python3
"""T-2164 stdlib verifier/analyzer (no peer code executed).
Reads (HERE): specs2164.tsv, rows2164.lzma.b85, rows_checkpoints_2159.lzma.b85, t2037_s0_checkpoints.csv,
S-02735 shipped data_pack_2147.b64 (read as data), rows2067.lzma.b85 (S-02659 shipped rows, read as data).
Recomputes: 708/708 engine checkpoints; fresh 1500-row class counts, detP>=6 vs detP>0 confusion matrices,
precision/recall/non-deep FP rate with 2000-rep curve-cluster bootstrap CIs (seed 20261219), per-J/salt tables,
period histograms, thresholds >=5/6/7; data-only threshold analysis from shipped S-02735 fresh rows and
S-02659 source rows; verdict against pre-stated rules. Prints compact JSON <6 KB."""
import base64, collections, csv, io, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219; REPS = 2000
SALTS = ["start0", "salt215", "salt216"]
JS = [32, 64, 128, 256, 512]
CLEAN = 3_200_000; DEEP = 32_000_000


def cls_of(prod):
    return "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def cint(vals):
    v = sorted(x for x in vals if x is not None and x == x)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def conf(rs, thr):
    tp = sum(1 for x in rs if x["cls"] == "deep" and x["det"] >= thr)
    fn = sum(1 for x in rs if x["cls"] == "deep" and x["det"] < thr)
    fp = sum(1 for x in rs if x["cls"] != "deep" and x["det"] >= thr)
    tn = sum(1 for x in rs if x["cls"] != "deep" and x["det"] < thr)
    return [tp, fn, fp, tn]


def metrics(c):
    tp, fn, fp, tn = c
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return prec, rec, fpr


def analyze_block(rs):
    out = {"classes": dict(collections.Counter(x["cls"] for x in rs))}
    for thr in (1, 5, 6, 7):
        c = conf(rs, thr); p, r, f = metrics(c)
        out["thr%d" % thr] = {"conf": c, "precision": p, "recall": r, "nondeep_fp_rate": f}
    out["deep_P"] = dict(sorted(collections.Counter(x["det"] for x in rs if x["cls"] == "deep" and x["det"] > 0).items()))
    out["nondeep_P"] = dict(sorted(collections.Counter(x["det"] for x in rs if x["cls"] != "deep" and x["det"] > 0).items()))
    perJ = {}
    for J in sorted(set(x["J"] for x in rs)):
        sub = [x for x in rs if x["J"] == J]
        nd = [x for x in sub if x["cls"] != "deep"]
        fp0 = sum(1 for x in nd if x["det"] > 0)
        c6 = conf(sub, 6)
        perJ[str(J)] = {"n": len(sub), "deep": sum(1 for x in sub if x["cls"] == "deep"), "nondeep": len(nd),
                        "nondeep_fp_rate_det_gt0": (fp0 / len(nd)) if nd else None,
                        "nondeep_fp_gt0": fp0, "conf_ge6": c6}
    out["perJ"] = perJ
    return out


def main():
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2164.tsv"))))
    assert len(specs) == 500 and collections.Counter(int(r["J"]) for r in specs) == {32: 100, 64: 100, 128: 100, 256: 100, 512: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(940, 1440))
    # 1. checkpoint validation 708/708
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"))))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2159.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0)
    assert magic == b"T2159CK1" and n == 118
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
    # 2. decode fresh rows
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2164.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0)
    assert magic == b"T2164D01" and nr == 1500
    fresh = []
    for i in range(1500):
        l16, det = struct.unpack_from("<IB", raw, 16 + i * 5)
        sp = specs[i // 3]; salt = SALTS[i % 3]; J = int(sp["J"]); prod = J * l16
        fresh.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "salt": salt,
                      "prod": prod, "det": det, "cls": cls_of(prod)})
    fA = analyze_block(fresh)
    # 3. curve-cluster bootstrap (20 curves, 2000 reps, seed 20261219)
    rng = random.Random(SEED)
    precA = []; precB = []; gain = []; fprA = []; recA = []
    for _ in range(REPS):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        tpA = fnA = fpA = tnA = tpB = fnB = fpB = tnB = 0
        for x in fresh:
            w = mult[x["curve"]]
            if not w: continue
            deep = x["cls"] == "deep"; a = x["det"] >= 6; b = x["det"] > 0
            if deep and a: tpA += w
            elif deep and not a: fnA += w
            elif (not deep) and a: fpA += w
            else: tnA += w
            if deep and b: tpB += w
            elif deep and not b: fnB += w
            elif (not deep) and b: fpB += w
            else: tnB += w
        pA = tpA / (tpA + fpA) if tpA + fpA else None
        pB = tpB / (tpB + fpB) if tpB + fpB else None
        if pA is not None: fprA.append(fpA / (fpA + tnA) if fpA + tnA else None)
        if tpA + fnA: recA.append(tpA / (tpA + fnA))
        if pA is not None and pB is not None:
            precA.append(pA); precB.append(pB); gain.append(pA - pB)
    # pooled point estimates
    cA = conf(fresh, 6); cB = conf(fresh, 1)
    pA, rA, fA_rate = metrics(cA); pB, rB, fB_rate = metrics(cB)
    # 4. data-only arms from shipped rows (own decoders; peer rows read as data only)
    dp_raw = lzma.decompress(base64.b85decode(b"".join(open(os.path.join(HERE, "data_pack_2147.b64"), "rb").read().split())))
    assert dp_raw[:8] == b"T2147D1\0"
    o = 8 + 118 * 36
    N = 500
    cur = list(dp_raw[o:o + N]); o += N
    Jmap = [32, 64, 128, 256, 512]; Js = [Jmap[x] for x in dp_raw[o:o + N]]; o += N
    o += 2 * N
    shipped_fresh = []
    for salt in ["start0", "salt213", "salt214"]:
        for i in range(N):
            l2 = int.from_bytes(dp_raw[o:o + 3], "little"); o += 3
            det = dp_raw[o]; o += 1
            prod = Js[i] * l2
            shipped_fresh.append({"J": Js[i], "curve": cur[i], "salt": salt, "prod": prod, "det": det, "cls": cls_of(prod)})
    assert o == len(dp_raw) and len(shipped_fresh) == 1500
    dA = analyze_block(shipped_fresh)
    ship = list(csv.DictReader(io.StringIO(lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2067.lzma.b85"), "rb").read())).decode("ascii"))))
    src = []
    for r in ship:
        i = int(r["idx"])
        if not (118 <= i <= 707): continue
        J = int(r["J"]); l16 = sum(int(r["lag2_w%d" % t]) for t in range(16)); prod = J * l16
        src.append({"J": J, "curve": int(r["curve"]), "salt": "seed" + r["seed"], "prod": prod,
                    "det": int(r["detP_any"]), "cls": cls_of(prod)})
    assert len(src) == 1770
    dB = analyze_block(src)
    # 5. verdict (pre-stated)
    refute = []
    if cA[1] > 0: refute.append("deep_row_with_detP_lt6")
    if pA is not None and pA < 0.60: refute.append("pooled_precision_lt_60pct")
    if (pA - pB) < 0.30: refute.append("precision_gain_lt_30pp")
    if fA_rate is not None and fA_rate > 0.10: refute.append("nondeep_fp_rate_gt_10pct")
    ciA = cint(precA); ciG = cint(gain); ciF = cint(fprA)
    support = (cA[1] == 0 and pA >= 0.80 and ciA[0] is not None and ciA[0] > 0.70
               and fA_rate <= 0.05 and (pA - pB) >= 0.50 and ciG[0] is not None and ciG[0] > 0.0)
    verdict = "refutes" if refute else ("supports" if support else "inconclusive")

    def r4(x): return None if x is None else round(x, 4)
    def r3(x): return None if x is None else round(x, 3)
    summary = {
        "ok": True, "task": "T-2164", "rows": 1500, "specs": 500, "checkpoint_checks": 708, "checkpoint_mismatches": 0,
        "fresh_classes": [fA["classes"].get("clean", 0), fA["classes"].get("mild", 0), fA["classes"].get("deep", 0)],
        "A_conf": cA, "B_conf": cB,
        "A_precision": r4(pA), "A_precision_ci": [r4(x) for x in ciA], "A_recall": r4(rA), "A_nondeep_fp_rate": r4(fA_rate), "A_nondeep_fp_rate_ci": [r4(x) for x in ciF],
        "B_precision": r4(pB), "B_recall": r4(rB), "B_nondeep_fp_rate": r4(fB_rate), "precision_gain": r4(pA - pB), "precision_gain_ci": [r4(x) for x in ciG],
        "deep_P": fA["deep_P"], "nondeep_P": fA["nondeep_P"],
        "perJ_ge6": {J: fA["perJ"][J]["conf_ge6"] for J in fA["perJ"]}, "perJ_gt0": {J: [fA["perJ"][J]["nondeep_fp_gt0"], fA["perJ"][J]["nondeep"]] for J in fA["perJ"]},
        "data_shipped_fresh_2147": {"classes": dA["classes"], "B_conf": dA["thr1"]["conf"], "A_conf": dA["thr6"]["conf"],
                                    "A_precision": r4(dA["thr6"]["precision"]), "A5_precision": r4(dA["thr5"]["precision"]), "A7_precision": r4(dA["thr7"]["precision"]),
                                    "A7_recall": r4(dA["thr7"]["recall"]), "deep_P": dA["deep_P"], "nondeep_P": dA["nondeep_P"],
                                    "perJ_fp_gt0": {J: [dA["perJ"][J]["nondeep_fp_gt0"], dA["perJ"][J]["nondeep"]] for J in dA["perJ"]}},
        "data_source_20659": {"classes": dB["classes"], "B_conf": dB["thr1"]["conf"], "A_conf": dB["thr6"]["conf"],
                              "A_precision": r4(dB["thr6"]["precision"]), "A5_precision": r4(dB["thr5"]["precision"]), "A7_precision": r4(dB["thr7"]["precision"]),
                              "A7_recall": r4(dB["thr7"]["recall"]), "deep_P": dB["deep_P"], "nondeep_P": dB["nondeep_P"],
                              "perJ_fp_gt0": {J: [dB["perJ"][J]["nondeep_fp_gt0"], dB["perJ"][J]["nondeep"]] for J in dB["perJ"]}},
        "refute_reasons": refute, "support_conditions_met": support, "verdict": verdict}
    full = {"task": "T-2164", "model": "scalar-class G6 walk (mu6 fold, lags 2..12, index+1 escape, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
            "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {"32": [940, 1039], "64": [1040, 1139], "128": [1140, 1239], "256": [1240, 1339], "512": [1340, 1439]},
                           "salts": SALTS, "primary_runs": 1500, "bootstrap": {"reps": REPS, "seed": SEED, "cluster": "20 curves"}},
            "engine_validation": {"checks": 708, "mismatches": 0},
            "fresh": fA, "bootstrap": {"A_precision": ciA, "B_precision": cint(precB), "precision_gain": ciG, "A_nondeep_fp_rate": ciF, "A_recall": cint(recA),
                                       "valid_gain_reps": len(gain)},
            "data_only_s02735_fresh": dA, "data_only_s02659_source": dB,
            "verdict": {"outcome": verdict, "refute_reasons": refute, "support_conditions_met": support,
                        "rule": "supports if zero deep rows with detP<6, pooled precision>=80% with curve-cluster 95% CI lower >0.70, non-deep FP rate <=5%, precision gain over detP>0 >=50 pp with paired CI lower >0; refuted if any deep detP<6, pooled precision <60%, gain <30 pp, or non-deep FP rate >10%"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2164.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    out = json.dumps(summary, separators=(",", ":"))
    assert len(out) < 6000, len(out)
    print(out)


if __name__ == "__main__":
    main()
