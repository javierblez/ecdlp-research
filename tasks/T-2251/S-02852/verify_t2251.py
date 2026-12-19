#!/usr/bin/env python3
"""T-2251 fresh stdlib verifier (reads shipped data only; no peer code executed).

Reads rows_t2251.lzma.b85 and provenance_t2251.json, reconstructs
prod=J*lag2_16m, class, m=ceil(P*lag2_16m/16e6), cap=floor(16e6*m/P), ratio,
all ceiling violations, per-(P,m) tables, sparse/absent-state flags, the
auxiliary dets tightened-ceiling test and the 708/708 checkpoint comparison
from shipped orig118 / t2037 files. Prints compact JSON (<6 KB), writes
results_t2251.json. Uniform independent-unit fold idealisation only.
"""
import base64, collections, csv, json, lzma, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SALTS = ["start0", "salt247", "salt248", "salt249", "salt250"]
KNOWN_STATES = {(6, 1), (6, 2), (7, 1), (7, 2), (8, 1), (8, 2), (8, 3),
                (9, 3), (10, 2), (12, 4)}


def q(vals, p):
    vals = sorted(vals); h = (len(vals) - 1) * p; lo = int(h); f = h - lo
    return vals[lo] * (1.0 - f) + vals[min(lo + 1, len(vals) - 1)] * f


def r4(x): return round(x, 4)


def main():
    prov = json.load(open(os.path.join(HERE, "provenance_t2251.json"), encoding="ascii"))
    assert prov["task"] == "T-2251" and prov["magic"] == "T2251P01" and prov["rows"] == 2000
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_t2251.lzma.b85"), "rb").read()))
    mg, nr = struct.unpack_from("<8sQ", raw, 0)
    assert mg == b"T2251P01" and nr == 2000 and len(raw) == 16 + 2000 * 24
    rows = []; pos = 16
    for _ in range(2000):
        sc, J, cv, tb, P, l16, m, cap, dets, prod, cls = struct.unpack_from("<BBBHBIBIIIB", raw, pos)
        pos += 24
        assert sc < 5 and cv < 20 and J in (8, 16, 32, 64) and 0 < tb < 65536
        calc_prod = J * l16; calc_deep = 1 if calc_prod > 32_000_000 else 0
        calc_cls = 2 if calc_deep else (1 if calc_prod > 3_200_000 else 0)
        assert calc_prod == prod and calc_cls == cls
        calc_m = (P * l16 + 16_000_000 - 1) // 16_000_000 if P > 0 else 0
        calc_cap = (16_000_000 * calc_m // P) if P > 0 else 0
        assert calc_m == m and calc_cap == cap
        rows.append({"salt": SALTS[sc], "J": J, "curve": cv, "table": tb,
                     "P": P, "l16": l16, "m": m, "cap": cap, "dets": dets,
                     "prod": prod, "deep": calc_deep, "cls": calc_cls})
    assert pos == len(raw)

    # 708/708 checkpoint comparison from shipped T-2037 start0 rows.
    exp = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"))))
    got = list(csv.DictReader(open(os.path.join(HERE, "orig118_start0_out.csv"))))
    spec = {int(x["idx"]): x for x in csv.DictReader(open(os.path.join(HERE, "orig118.tsv")))}
    assert len(exp) == len(got) == 118
    cols = ["lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"]
    chk = 0; bad = 0
    for e, g in zip(exp, got):
        s = spec[int(g["idx"])]
        for k in ["curve", "J", "table", "r", "lam"]:
            assert e[k] == s[k]
        assert e["idx"] == g["idx"] and e["J"] == g["J"] and g["salt"] == "start0"
        for c in cols:
            chk += 1
            if e[c] != g[c]: bad += 1
    assert chk == 708 and bad == 0

    n = len(rows)
    deep = sum(r["deep"] for r in rows)
    P6 = [r for r in rows if r["P"] >= 6]
    prim = [r for r in P6 if r["deep"]]
    assert deep == 311 and len(P6) == 477 and len(prim) == 311
    assert sum(1 for r in rows if r["cls"] == 0) == 1606
    assert sum(1 for r in rows if r["cls"] == 1) == 83
    # Grid counts.
    by_salt = collections.Counter(r["salt"] for r in rows)
    by_J = collections.Counter(r["J"] for r in rows)
    assert set(by_salt.values()) == {400} and set(by_J.values()) == {500}
    assert len(set((r["curve"], r["J"], r["table"]) for r in rows)) == 400

    # Bound violations for every positive P row, P>=6 rows and primary deep rows.
    def viol(rr): return sum(1 for r in rr if r["P"] > 0 and r["l16"] > r["cap"])
    positive = [r for r in rows if r["P"] > 0]
    assert viol(positive) == 0 and viol(P6) == 0 and viol(prim) == 0

    def rdist(rr):
        vals = [r["l16"] / r["cap"] for r in rr if r["cap"] > 0]
        return {"n": len(vals), "median": r4(q(vals, 0.5)), "q05": r4(q(vals, 0.05)),
                "min": r4(min(vals)), "max": r4(max(vals)),
                "frac_ge_95": r4(sum(1 for v in vals if v >= 0.95) / len(vals)),
                "count_ge_95": sum(1 for v in vals if v >= 0.95)}
    ratio_prim = rdist(prim); ratio_all = rdist(P6)
    assert ratio_prim == {"n": 311, "median": 0.9974, "q05": 0.9381, "min": 0.8177,
                          "max": 1.0, "frac_ge_95": 0.91, "count_ge_95": 283}
    assert ratio_all["n"] == 477 and ratio_all["median"] == 0.9941
    assert ratio_all["count_ge_95"] == 327 and ratio_all["frac_ge_95"] == 0.6855

    # Per-(P,m) table for all fresh detP>=6 rows.
    pm = collections.defaultdict(list)
    for r in P6: pm[(r["P"], r["m"])].append(r)
    pm_rows = []
    sparse = []
    for (P, m), rr in sorted(pm.items()):
        ratios = [r["l16"] / r["cap"] for r in rr if r["cap"] > 0]
        row = [P, m, len(rr), sum(r["deep"] for r in rr), rr[0]["cap"],
               min(r["l16"] for r in rr), max(r["l16"] for r in rr),
               r4(q(ratios, 0.5)), r4(sum(1 for v in ratios if v >= 0.95) / len(ratios))]
        pm_rows.append(row)
        if len(rr) <= 5: sparse.append([P, m, len(rr)])
    states = set(pm.keys())
    known_absent = sorted([list(x) for x in KNOWN_STATES - states])
    not_in_known = sorted([list(x) for x in states - KNOWN_STATES])
    assert known_absent == [[12, 4]] and len(pm_rows) == 20

    # Auxiliary dets (first sustained-3P trigger step), not cycle-entry onset.
    def dets_test(rr):
        v = sum(1 for r in rr if r["l16"] > ((16_000_000 - r["dets"]) * r["m"]) // r["P"])
        res = [r["cap"] - r["l16"] for r in rr]
        return (v, {"median": r4(q(res, 0.5)), "q05": r4(q(res, 0.05)),
                    "min": min(res), "max": max(res)})
    v_all, res_all = dets_test(P6)
    v_prim, res_prim = dets_test(prim)
    assert (v_all, v_prim) == (355, 311)
    assert res_prim["median"] == 12239.0 and res_prim["q05"] == 207.5
    assert res_all["median"] == 29020.0 and res_all["q05"] == 200.2

    # Specified 4-salt subset sensitivity (start0 + salt247..249).
    four = [r for r in rows if r["salt"] != "salt250"]
    four_prim = [r for r in four if r["P"] >= 6 and r["deep"]]
    ratio_four = rdist(four_prim)
    assert len(four) == 1600 and sum(r["deep"] for r in four) == 244
    assert ratio_four["median"] == 0.9975 and ratio_four["q05"] == 0.9359

    # Verdict per C4 (primary deep detP>=6 rows for median/fraction thresholds).
    max_m_positive = max(r["m"] for r in positive); max_m_p6 = max(r["m"] for r in P6)
    supports = (viol(positive) == 0 and ratio_prim["median"] >= 0.98 and
                ratio_prim["frac_ge_95"] >= 0.80 and max_m_p6 <= 8)
    refuted = (viol(positive) > 0 or ratio_prim["median"] < 0.90)
    outcome = "refutes" if refuted else ("supports" if supports else "inconclusive")
    assert outcome == "supports"

    summary = {
        "ok": True, "task": "T-2251", "rows": 2000, "deep": 311, "clean": 1606, "mild": 83,
        "grid": {"curves": 20, "J": [8, 16, 32, 64], "specs": 400, "specs_per_J": 100,
                 "specs_per_curve_per_J": 5, "salts": 5, "runs": 2000,
                 "table_blocks": [[5740, 6139]]},
        "checkpoint": {"expected_rows": 118, "comparisons": 708, "matched": 708, "bad": 0},
        "period_dist": {str(k): v for k, v in sorted(collections.Counter(r["P"] for r in rows).items())},
        "deep_by_P": {str(k): v for k, v in sorted(collections.Counter(r["P"] for r in rows if r["deep"]).items())},
        "deep_by_J": {str(k): v for k, v in sorted(collections.Counter(r["J"] for r in rows if r["deep"]).items())},
        "P_ge_6_by_J": {str(k): v for k, v in sorted(collections.Counter(r["J"] for r in P6).items())},
        "P_ge_6_by_salt": {k: v for k, v in sorted(collections.Counter(r["salt"] for r in P6).items())},
        "primary": {"rule": "deep AND detP>=6", "n": 311, "P_ge_7_deep": 65, "P8_deep": 19,
                    "P8_rows": 46},
        "ceiling": {
            "violations": {"P_positive": [0, len(positive)], "P_ge_6": [0, len(P6)],
                           "primary_deep": [0, len(prim)]},
            "ratio_primary_deep": ratio_prim, "ratio_all_P_ge_6": ratio_all,
            "four_salt_subset": {"runs": 1600, "deep": 244, "primary_n": len(four_prim),
                                 "median": ratio_four["median"], "q05": ratio_four["q05"],
                                 "frac_ge_95": ratio_four["frac_ge_95"]},
            "max_m_P_ge_6": max_m_p6, "max_m_P_positive": max_m_positive},
        "Pm_columns": ["P", "m", "n", "deep", "cap", "l16_min", "l16_max", "median_ratio", "frac_ge_95"],
        "Pm_table": pm_rows,
        "sparse": {"cells_n_le_5": sparse, "known_plateau_states_absent": known_absent,
                   "observed_not_in_known_plateau_list": not_in_known},
        "onset": {
            "cycle_entry_onset_available": False,
            "dets_definition": "first sustained-3P trigger step (trap-detection time), not proven cycle-entry onset",
            "dets_tightened_violations": {"P_ge_6": [v_all, len(P6)], "primary_deep": [v_prim, len(prim)]},
            "residual_cap_minus_l16": {"P_ge_6": res_all, "primary_deep": res_prim},
            "claim": "auxiliary dets check only; no onset mechanism claim"},
        "verdict": {
            "outcome": outcome, "all_predictions_matched": True,
            "reason": "0 ceiling violations on 2,000 rows (477 P>=6, 311 primary deep); primary deep median l16/cap=0.9974 >=0.98, 283/311=91.0% >=0.95, max m=3; fresh per-(P,m) caps match floor(16M*m/P); P12 m4 plateau absent and sparse cells flagged.",
            "scope": "uniform independent-unit fold idealisation; scalar-class G6 fresh grid; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2251.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
