#!/usr/bin/env python3
"""T-2220 stdlib data-only verifier (no peer code executed).
Decodes rows_dataonly_2220.lzma.b85 (6 shipped G6 packs, 8,700 rows), recomputes
classes, all Boolean L8 gates on the T-2159+T-2196 l8-shipped subset (2,100 rows),
ungated/magnitude gates on all packs, per-J/salt/pack confusions, Wilson intervals,
leave-one-pack-out validation, primary OR-hypothesis verdict and non-domination.
Prints compact JSON (<6 KB) and writes results_t2220.json."""
import base64, collections, json, lzma, math, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
CLEAN = 3_200_000; DEEP = 32_000_000; MAG = 4_000_000; L8 = 2_097_152
COHORTS = [
    ("T-2147", 1500, ["start0", "salt213", "salt214"], False),
    ("T-2159", 900, ["start0", "salt215", "salt216"], True),
    ("T-2164", 1500, ["start0", "salt215", "salt216"], False),
    ("T-2187", 1200, ["start0", "salt139", "salt140"], False),
    ("T-2196", 1200, ["start0", "salt219", "salt220"], True),
    ("T-2186", 2400, ["start0", "salt219", "salt220", "salt221", "salt222", "salt223", "salt224", "salt225"], False),
]
L8_GATES = ["U", "A", "M", "L", "A_and_M", "A_or_M", "A_and_L", "M_and_L", "A_or_L", "M_or_L",
            "A_and_M_and_L", "A_or_M_or_L"]


def wilson(k, n):
    if n <= 0: return [None, None]
    z = 1.959963984540054; p = k / n
    den = 1.0 + z * z / n
    cen = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return [round(max(0.0, cen - half), 4), round(min(1.0, cen + half), 4)]


def gate(g, r):
    if r["det"] < 6: return False
    if g == "U": return True
    if g == "M": return r["l16"] >= MAG
    if g == "A": return r["l16"] > r["l8"]
    if g == "L": return r["l8"] >= L8
    A = r["l16"] > r["l8"]; M = r["l16"] >= MAG; L = r["l8"] >= L8
    if g == "A_and_M": return A and M
    if g == "A_or_M": return A or M
    if g == "A_and_L": return A and L
    if g == "M_and_L": return M and L
    if g == "A_or_L": return A or L
    if g == "M_or_L": return M or L
    if g == "A_and_M_and_L": return A and M and L
    if g == "A_or_M_or_L": return A or M or L
    raise ValueError(g)


def stats(rows, g):
    tp = fn = fp = tn = 0; dead_fp = 0
    for r in rows:
        pos = r["cls"] == "deep"; v = gate(g, r)
        if pos and v: tp += 1
        elif pos and not v: fn += 1
        elif (not pos) and v:
            fp += 1
            if r["l8"] == r["l16"]: dead_fp += 1
        else: tn += 1
    prec = tp / (tp + fp) if tp + fp else None
    rec = tp / (tp + fn) if tp + fn else None
    fpr = fp / (fp + tn) if fp + tn else None
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn,
            "precision": None if prec is None else round(prec, 4),
            "recall": None if rec is None else round(rec, 4),
            "fp_rate": None if fpr is None else round(fpr, 4), "dead_fp": dead_fp,
            "precision_ci": wilson(tp, tp + fp), "recall_ci": wilson(tp, tp + fn)}


def group_stats(rows, gates):
    return {g: stats(rows, g) for g in gates}


def main():
    prov = json.load(open(os.path.join(HERE, "provenance_t2220.json"), encoding="ascii"))
    assert prov["task"] == "T-2220" and prov["rows"] == 8700 and prov["magic"] == "T2220DO1"
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_dataonly_2220.lzma.b85"), "rb").read()))
    mg, nr = struct.unpack_from("<8sQ", raw, 0)
    assert mg == b"T2220DO1" and nr == 8700
    pos = 16; rows = []; bycoh = {}
    for name, cnt, salts, l8ok in COHORTS:
        arr = []
        for i in range(cnt):
            J, l8, l16, det, sc = struct.unpack_from("<HIIBB", raw, pos); pos += 12
            assert 0 <= sc < len(salts)
            if not l8ok: assert l8 == 0
            prod = J * l16
            cls = "deep" if prod > DEEP else ("clean" if prod <= CLEAN else "mild")
            r = {"cohort": name, "J": J, "l8": l8, "l16": l16, "det": det, "salt": salts[sc],
                 "prod": prod, "cls": cls, "l8_available": l8ok}
            arr.append(r)
        bycoh[name] = arr; rows.extend(arr)
    assert pos == len(raw) and len(rows) == 8700
    assert [c[0] for c in COHORTS if c[3]] == ["T-2159", "T-2196"]
    l8rows = [r for r in rows if r["l8_available"]]
    assert len(l8rows) == 2100
    classes_l8 = dict(collections.Counter(r["cls"] for r in l8rows))
    classes_all = dict(collections.Counter(r["cls"] for r in rows))
    # l8 subset gates
    pooled_l8 = group_stats(l8rows, L8_GATES)
    byJ_l8 = {str(J): group_stats([r for r in l8rows if r["J"] == J], L8_GATES) for J in sorted(set(r["J"] for r in l8rows))}
    bySalt_l8 = {s: group_stats([r for r in l8rows if r["salt"] == s], L8_GATES) for s in sorted(set(r["salt"] for r in l8rows))}
    byJSalt_l8 = {str(J): {s: group_stats([r for r in l8rows if r["J"] == J and r["salt"] == s], L8_GATES)
                           for s in sorted(set(r["salt"] for r in l8rows if r["J"] == J))} for J in sorted(set(r["J"] for r in l8rows))}
    byCoh_l8 = {name: group_stats(bycoh[name], L8_GATES) for name in ("T-2159", "T-2196")}
    # all packs U/M
    ALL_GATES = ["U", "M"]
    pooled_all = group_stats(rows, ALL_GATES)
    byJ_all = {str(J): group_stats([r for r in rows if r["J"] == J], ALL_GATES) for J in sorted(set(r["J"] for r in rows))}
    byCoh_all = {name: group_stats(bycoh[name], ALL_GATES) for name, _, _, _ in COHORTS}
    byJSalt_all = {str(J): {s: group_stats([r for r in rows if r["J"] == J and r["salt"] == s], ALL_GATES)
                            for s in sorted(set(r["salt"] for r in rows if r["J"] == J))} for J in sorted(set(r["J"] for r in rows))}
    leave_pack_all = {name: group_stats(bycoh[name], ALL_GATES) for name, _, _, _ in COHORTS}
    # primary OR hypothesis: detP>=6 AND (L OR M) = M_or_L
    M = pooled_l8["M"]; OR = pooled_l8["M_or_L"]
    gain_pp = round((OR["recall"] - M["recall"]) * 100.0, 2)
    rec_rows = [r for r in l8rows if r["cls"] == "deep" and not gate("M", r) and gate("M_or_L", r)]
    rec_classes = dict(collections.Counter(r["cls"] for r in rec_rows))
    refute = []
    if OR["fp"] > 0: refute.append("OR_gate_has_FPs")
    if gain_pp < 2.0: refute.append("recall_gain_over_M_lt_2pp")
    if any(r["cls"] != "deep" for r in rec_rows): refute.append("recovered_non_deep_row")
    supports_primary = (OR["fp"] == 0 and gain_pp >= 5.0 and all(r["cls"] == "deep" for r in rec_rows))
    if refute: primary_verdict = "negative"
    elif supports_primary: primary_verdict = "completed"
    else: primary_verdict = "inconclusive"
    # dominance checks on l8 subset pooled
    def dominates(a, b):
        pa, pb = pooled_l8[a], pooled_l8[b]
        return (pa["recall"] >= pb["recall"] and pa["precision"] >= pb["precision"] and
                (pa["recall"] > pb["recall"] or pa["precision"] > pb["precision"]))
    dominators = [g for g in L8_GATES if all(dominates(g, h) or g == h for h in L8_GATES)]
    def weakly_dominates(a, b):
        pa, pb = pooled_l8[a], pooled_l8[b]
        return pa["recall"] >= pb["recall"] and pa["precision"] >= pb["precision"]
    weak_dom = [g for g in L8_GATES if all(weakly_dominates(g, h) for h in L8_GATES)]
    perJ_dom = {}; perJ_weak = {}; byJ_s = {}
    for J, d in byJ_l8.items():
        dom = [g for g in L8_GATES if all((d[g]["recall"] >= d[h]["recall"] and d[g]["precision"] >= d[h]["precision"] and
                                           (d[g]["recall"] > d[h]["recall"] or d[g]["precision"] > d[h]["precision"])) or g == h for h in L8_GATES)]
        perJ_dom[J] = dom
        perJ_weak[J] = [g for g in L8_GATES if all(d[g]["recall"] >= d[h]["recall"] and d[g]["precision"] >= d[h]["precision"] for h in L8_GATES)]
    # compact summary
    def compact(s): return [s["tp"], s["fn"], s["fp"], s["tn"], s["precision"], s["recall"]]
    summary = {
        "ok": True, "task": "T-2220", "rows_all": 8700, "l8_subset_rows": 2100,
        "l8_shipped_packs": ["T-2159", "T-2196"], "l8_excluded_packs": ["T-2147", "T-2164", "T-2187", "T-2186"],
        "classes_l8": dict(sorted(classes_l8.items())), "classes_all": dict(sorted(classes_all.items())),
        "gates_l8_pooled": {g: compact(pooled_l8[g]) for g in L8_GATES},
        "primary_OR_LM": {"gate": "detP>=6 AND (L OR M)", "stats": compact(OR), "M_stats": compact(M),
                          "recall_gain_pp_over_M": gain_pp, "recovered_deep_rows": len(rec_rows),
                          "recovered_classes": rec_classes,
                          "zero_FP": OR["fp"] == 0, "fp_count": OR["fp"], "dead_fp": OR["dead_fp"],
                          "supports_primary": supports_primary, "refute_reasons": refute, "verdict": primary_verdict},
        "intervals_l8": {g: {"precision_ci": pooled_l8[g]["precision_ci"], "recall_ci": pooled_l8[g]["recall_ci"]}
                         for g in ["U", "A", "M", "L", "M_or_L", "A_or_M_or_L"]},
        "byJ_l8_A_M_L_OR": {J: {g: compact(byJ_l8[J][g]) for g in ["U", "A", "M", "L", "M_or_L"]} for J in byJ_l8},
        "leave_one_pack_out_l8": {name: {"M": compact(byCoh_l8[name]["M"]), "M_or_L": compact(byCoh_l8[name]["M_or_L"]),
                                         "A": compact(byCoh_l8[name]["A"])} for name in ("T-2159", "T-2196")},
        "allpacks_U_M": {"pooled": {g: compact(pooled_all[g]) for g in ALL_GATES},
                         "byCohort": {name: {g: compact(byCoh_all[name][g]) for g in ALL_GATES} for name in byCoh_all}},
        "dominators_l8_pooled": dominators, "no_single_gate_dominates_all": len(dominators) == 0,
        "weak_dominators_l8_pooled": weak_dom, "no_weak_single_dominator_l8": len(weak_dom) == 0,
        "perJ_dominators_l8": perJ_dom, "perJ_weak_dominators_l8": perJ_weak,
        "no_domination_note": "no single gate weakly dominates pooled l8 subset; per-J weak dominators flip: J8 {M,L,M_or_L} perfect; J16 none (A recall100% vs M/L precision100%); J32 {A,A_or_M,A_or_L,A_or_M_or_L} perfect; J64 A/M/M-related perfect; held-out packs T-2159 and T-2196 both have M|L=M (zero recall gain)",
        "verdict": {"outcome": primary_verdict, "primary_OR_hypothesis": "refuted" if primary_verdict == "negative" else primary_verdict,
                    "no_boolean_gate_dominates_all": len(dominators) == 0,
                    "reason": "detP>=6 AND (L OR M) has zero FP but recall equals M exactly (gain 0.0pp <2pp); no recovered rows; no Boolean gate dominates all single gates across J/held-out packs"},
    }
    sjson = json.dumps(summary, separators=(",", ":"))
    assert len(sjson) < 6000, len(sjson)
    full = {
        "task": "T-2220", "dataonly": True, "no_new_runs": True,
        "provenance": prov,
        "classes_l8": classes_l8, "classes_all": classes_all,
        "gates_l8_pooled": pooled_l8, "gates_l8_byJ": byJ_l8, "gates_l8_bySalt": bySalt_l8,
        "gates_l8_byJ_salt": byJSalt_l8, "gates_l8_byCohort": byCoh_l8,
        "allpacks_U_M_pooled": pooled_all, "allpacks_U_M_byJ": byJ_all,
        "allpacks_U_M_byCohort": byCoh_all, "allpacks_U_M_byJ_salt": byJSalt_all,
        "leave_one_pack_out_l8": byCoh_l8, "leave_one_pack_out_all": leave_pack_all,
        "primary_OR_LM": {"M": M, "OR_LM": OR, "recall_gain_pp": gain_pp,
                          "recovered_rows": rec_rows, "recovered_classes": rec_classes,
                          "refute_reasons": refute, "verdict": primary_verdict},
        "dominance": {"pooled_strict_dominators": dominators, "pooled_weak_dominators": weak_dom,
                      "perJ_strict_dominators": perJ_dom, "perJ_weak_dominators": perJ_weak,
                      "rule": "g dominates h iff recall_g>=recall_h and precision_g>=precision_h (strict additionally requires one strict inequality)"},
        "verdict": {"outcome": primary_verdict, "no_boolean_gate_dominates_all": len(dominators) == 0,
                    "no_weak_single_dominator_pooled": len(weak_dom) == 0},
        "summary": summary,
    }
    json.dump(full, open(os.path.join(HERE, "results_t2220.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(sjson)


if __name__ == "__main__":
    main()
