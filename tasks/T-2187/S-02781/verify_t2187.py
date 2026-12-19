#!/usr/bin/env python3
"""T-2187 stdlib verifier/analyzer (no peer code executed).
Reads specs2187.tsv, rows2187.lzma.b85, rows_checkpoints_2187.lzma.b85, t2037_s0_checkpoints.csv.
Recomputes 708/708 checkpoint validation, classes, deep-row period histograms, per-J/P median prod,
within-J centered slope of log2(prod) on P with 2000-rep curve-cluster bootstrap 95% CI (seed 20261219),
per-J P>=7 vs P=6 median ratios, combined lower-prod AUC and verdict. Prints compact JSON < 6 KB."""
import base64, collections, csv, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219; REPS = 2000
JS = [8, 16, 32, 64]
SALTS = ["start0", "salt139", "salt140"]
CLEAN = 3_200_000; DEEP = 32_000_000


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def ci(vals):
    v = sorted(x for x in vals if x is not None and x == x)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def wslope(rows, mult):
    # within-J weighted centered slope of y=log2(prod) on P; rows have curve, J, P, y, w=mult[curve]
    num = 0.0; den = 0.0
    byJ = collections.defaultdict(list)
    for r in rows:
        w = mult[r["curve"]]
        if w: byJ[r["J"]].append((r["P"], r["y"], w))
    for J, grp in byJ.items():
        W = sum(w for _, _, w in grp)
        if W <= 0: continue
        mx = sum(p * w for p, _, w in grp) / W
        my = sum(y * w for _, y, w in grp) / W
        for p, y, w in grp:
            num += w * (p - mx) * (y - my)
            den += w * (p - mx) ** 2
    if den <= 0: return None
    return num / den


def median(vals):
    v = sorted(vals); n = len(v)
    if n == 0: return None
    return v[n // 2] if n % 2 else 0.5 * (v[n // 2 - 1] + v[n // 2])


def main():
    specs = list(csv.DictReader(open(os.path.join(HERE, "specs2187.tsv"))))
    assert len(specs) == 400 and collections.Counter(int(r["J"]) for r in specs) == {8: 100, 16: 100, 32: 100, 64: 100}
    assert sorted(set(int(r["table"]) for r in specs)) == list(range(1840, 2240))
    # checkpoints
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"))))
    rawc = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_checkpoints_2187.lzma.b85"), "rb").read()))
    magic, n = struct.unpack_from("<8sQ", rawc, 0); assert magic == b"T2187CK1" and n == 118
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
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows2187.lzma.b85"), "rb").read()))
    magic, nr = struct.unpack_from("<8sQ", raw, 0); assert magic == b"T2187D01" and nr == 1200
    rows = []
    for i in range(1200):
        l16, det = struct.unpack_from("<IB", raw, 16 + i * 5)
        sp = specs[i // 3]; J = int(sp["J"]); prod = J * l16
        cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
        rows.append({"idx": int(sp["idx"]), "curve": int(sp["curve"]), "J": J, "salt": SALTS[i % 3],
                     "prod": prod, "det": det, "cls": cls})
    # classes & deep rows
    classes = {J: dict(collections.Counter(r["cls"] for r in rows if r["J"] == J)) for J in JS}
    deep = [r for r in rows if r["cls"] == "deep"]
    deep_flagged = [r for r in deep if r["det"] > 0]
    deep_P = collections.Counter(r["det"] for r in deep_flagged)
    perJ = {}
    for J in JS:
        rs = [r for r in deep if r["J"] == J]
        p6 = [r["prod"] for r in rs if r["det"] == 6]
        p7 = [r["prod"] for r in rs if r["det"] >= 7]
        byP = collections.defaultdict(list)
        for r in rs:
            if r["det"] > 0: byP[r["det"]].append(r["prod"])
        perJ[str(J)] = {"n_deep": len(rs), "n_P6": len(p6), "n_Pge7": len(p7),
                        "P_hist": dict(sorted(collections.Counter(r["det"] for r in rs if r["det"] > 0).items())),
                        "median_by_P": {str(P): median(v) for P, v in sorted(byP.items())},
                        "median_P6": median(p6), "median_Pge7": median(p7),
                        "ratio_Pge7_over_P6": (median(p7) / median(p6)) if (p6 and p7 and median(p6)) else None,
                        "negative_ratio": bool(p6 and p7 and median(p7) < median(p6) and len(p7) >= 8)}
    pooled_by_P = collections.defaultdict(list)
    for r in deep_flagged: pooled_by_P[r["det"]].append(r["prod"])
    pooled_by_P = {str(P): [len(v), median(v)] for P, v in sorted(pooled_by_P.items())}
    # point slope
    dr = [{"curve": r["curve"], "J": r["J"], "P": r["det"], "y": math.log2(r["prod"])} for r in deep_flagged]
    point_slope = wslope(dr, [1] * 20)
    # curve-cluster bootstrap
    rng = random.Random(SEED); boot = []
    for _ in range(REPS):
        mult = [0] * 20
        for _k in range(20): mult[rng.randrange(20)] += 1
        s = wslope(dr, mult)
        if s is not None: boot.append(s)
    slope_ci = ci(boot)
    # combined AUC (P>=7 has lower prod than P=6): probability prod7 < prod6 + 0.5 ties
    p6_all = [r for r in deep if r["det"] == 6]
    p7_all = [r for r in deep if r["det"] >= 7]
    win = 0; tie = 0; tot = 0
    for a in p7_all:
        for b in p6_all:
            tot += 1
            if a["prod"] < b["prod"]: win += 1
            elif a["prod"] == b["prod"]: tie += 1
    auc_lower = ((win + 0.5 * tie) / tot) if tot else None
    # P1/P2/P3 tests
    good_J = [J for J in JS if perJ[str(J)]["negative_ratio"]]
    P1 = point_slope is not None and point_slope <= -0.08 and slope_ci[1] is not None and slope_ci[1] < 0
    P2 = len(good_J) >= 2
    P3 = auc_lower is not None and auc_lower >= 0.60
    supports_all = P1 and P2 and P3
    refute = []
    if point_slope is None or point_slope >= 0 or (slope_ci[0] is not None and slope_ci[0] <= 0 <= slope_ci[1]):
        refute.append("slope_ge_0_or_CI_includes_0")
    if auc_lower is not None and auc_lower <= 0.50:
        refute.append("combined_lower_prod_AUC_le_0.50")
    verdict = "refutes" if refute else ("supports" if supports_all else "inconclusive")

    def r4(x): return None if x is None else round(x, 4)
    def r1(x): return None if x is None else round(x, 1)
    summary = {"ok": True, "task": "T-2187", "rows": 1200, "specs": 400, "checkpoint_checks": 708, "checkpoint_mismatches": 0,
        "deep_total": len(deep), "deep_flagged": len(deep_flagged), "deep_P_hist": dict(sorted(deep_P.items())),
        "pooled_median_by_P": {P: [n, r1(m)] for P, (n, m) in pooled_by_P.items()},
        "classes_by_J": {J: [classes[J].get("clean", 0), classes[J].get("mild", 0), classes[J].get("deep", 0)] for J in JS},
        "perJ": {J: [perJ[str(J)]["n_deep"], perJ[str(J)]["n_P6"], perJ[str(J)]["n_Pge7"], r1(perJ[str(J)]["median_P6"]), r1(perJ[str(J)]["median_Pge7"]), r4(perJ[str(J)]["ratio_Pge7_over_P6"])] for J in JS},
        "perJ_negative_ratio": [J for J in JS if perJ[str(J)]["negative_ratio"]],
        "slope_withinJ_centered": r4(point_slope), "slope_ci95": [r4(x) for x in slope_ci], "boot_valid": len(boot),
        "auc_lower_prod_Pge7_vs_P6": r4(auc_lower), "counts_P6_Pge7": [len(p6_all), len(p7_all)],
        "P1_slope": P1, "P2_two_J_strata": P2, "P3_auc": P3, "refute_reasons": refute, "verdict": verdict}
    full = {"task": "T-2187", "model": "scalar-class G6 walk (mu6 fold, mod-J mix64 index, lags 2..12 index+1 escape, SplitMix64 offsets, passive sustained-3P detector P=1..64), 44-bit curves; no wall-clock or o(sqrt(r)) claim",
            "fresh_grid": {"J": JS, "rows_per_J": 100, "table_blocks": {str(J): [1840 + 100 * i, 1939 + 100 * i] for i, J in enumerate(JS)},
                           "salts": SALTS, "primary_runs": 1200},
            "engine_validation": {"checks": 708, "mismatches": 0},
            "classes_by_J": classes, "deep_period_hist": dict(sorted(deep_P.items())),
            "pooled_median_by_P": pooled_by_P, "perJ": perJ,
            "slope": {"point": point_slope, "ci": slope_ci, "valid_boot": len(boot), "reps": REPS, "seed": SEED,
                                     "definition": "within-J centered OLS slope of log2(prod) on first 3P period P over deep rows (prod>32e6, detP>0); curve-cluster bootstrap resamples the 20 curves"},
            "auc": {"point": auc_lower, "definition": "P(prod of random P>=7 deep row < prod of random P=6 deep row) + 0.5 ties"},
            "tests": {"P1_slope_le_-0.08_ci_hi_lt_0": P1, "P2_at_least_2_J_with_ge8_Pge7_and_negative_median_ratio": P2, "P3_auc_ge_0.60": P3,
                      "refute_reasons": refute},
            "verdict": {"outcome": verdict,
                        "rule": "supports if pooled within-J slope <= -0.08 with 95% CI upper <0, at least two J strata with >=8 P>=7 deep rows each show negative median prod ratio (P>=7)/(P=6), and combined lower-prod AUC >=0.60; refuted if pooled slope >=0 or CI includes 0, or combined AUC <=0.50"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2187.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    out = json.dumps(summary, separators=(",", ":"))
    assert len(out) < 6000, len(out)
    print(out)


if __name__ == "__main__":
    main()
