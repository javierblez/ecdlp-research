#!/usr/bin/env python3
"""T-2090 standard-library verifier / analyzer (no peer code executed).

Reads from its own directory:
  inputs2067.lzma.b85                  fresh-row geometry (590 rows, idx 118..707; packed T-2067 inputs)
  source_windows_2067.lzma.b85         source lag2 4M/8M sums for shipped T-2067 seed0 (start0) and seed1 (salt205)
  frozen_scores.csv / frozen_sha256.txt  composite C frozen BEFORE target runs
  t2037_s0_checkpoints.csv             T-2037 start0 checkpoints (118 rows x 6 = 708)
  rows_checkpoints_orig118_start0.lzma.b85  fresh engine output on the 118 original rows
  rows_targets207_208.lzma.b85         fresh engine target output (590 rows x 2 salts)

Recomputes: engine checkpoint validation, source ranks and composite C from shipped
T-2067 rows, target labels, AUCs, paired bootstrap differences, late-hazard ratios,
cluster bootstrap 95% CIs (2000 reps, seed 20261219) and the pre-stated verdict.
Prints a compact JSON summary (also written to results_t2090.json with full precision).
"""
import base64, collections, csv, hashlib, io, json, lzma, math, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
REPS = 2000
SALTS = [("salt207", 0x53414C545F323037), ("salt208", 0x53414C545F323038)]


def decode_packed(name):
    raw = open(os.path.join(HERE, name), "rb").read()
    return lzma.decompress(base64.b85decode(raw)).decode("ascii")


def read_csv_text(text):
    return list(csv.DictReader(io.StringIO(text)))


def pct(sorted_vals, q):
    n = len(sorted_vals)
    if n == 0:
        return None
    h = (n - 1) * q
    lo = int(math.floor(h))
    frac = h - lo
    if lo + 1 < n:
        return sorted_vals[lo] * (1.0 - frac) + sorted_vals[lo + 1] * frac
    return sorted_vals[lo]


def ci(vals):
    v = sorted(vals)
    return [pct(v, 0.025), pct(v, 0.975)]


def midranks(mapping):
    order = sorted(mapping.keys(), key=lambda i: mapping[i])
    rk = {}
    pos = 0
    n = len(order)
    while pos < n:
        end = pos
        while end + 1 < n and mapping[order[end + 1]] == mapping[order[pos]]:
            end += 1
        avg = 0.5 * ((pos + 1) + (end + 1))
        for k in range(pos, end + 1):
            rk[order[k]] = avg
        pos = end + 1
    return rk


def make_groups(score, mild_sorted, clean_sorted):
    """Group labeled row indices by equal score, ascending."""
    allidx = sorted(mild_sorted + clean_sorted, key=lambda i: score[i])
    groups = []
    i = 0
    n = len(allidx)
    while i < n:
        j = i
        s = score[allidx[i]]
        while j + 1 < n and score[allidx[j + 1]] == s:
            j += 1
        ms = [allidx[k] for k in range(i, j + 1) if allidx[k] in mild_sorted]
        cs = [allidx[k] for k in range(i, j + 1) if allidx[k] in clean_sorted]
        groups.append((ms, cs))
        i = j + 1
    return groups


def weighted_metrics(groups, w, late, mild_idx, clean_idx):
    """Tie-aware weighted AUC from score groups and weighted late-HR."""
    WM = 0
    WC = 0
    prefix = 0
    num = 0.0
    for ms, cs in groups:
        mg = 0
        cg = 0
        for r in ms:
            mg += w[r]
        for r in cs:
            cg += w[r]
        if mg:
            num += mg * (prefix + 0.5 * cg)
            WM += mg
        if cg:
            prefix += cg
            WC += cg
    auc = num / (WM * WC) if WM > 0 and WC > 0 else None
    hr = None
    if WM > 0 and WC > 0:
        hm = 0.0
        hc = 0.0
        for r in mild_idx:
            if w[r]:
                hm += w[r] * late[r]
        for r in clean_idx:
            if w[r]:
                hc += w[r] * late[r]
        mm = hm / WM
        mc = hc / WC
        if mc > 0:
            hr = mm / mc
    return auc, hr


def main():
    # ---------- 1. inputs and T-2037 start0 checkpoint validation ----------
    inp = read_csv_text(decode_packed("inputs2067.lzma.b85"))
    assert len(inp) == 708
    fresh = [r for r in inp if r["origin"] == "fresh"]
    assert len(fresh) == 590
    fresh_idx = sorted(int(r["idx"]) for r in fresh)
    assert fresh_idx == list(range(118, 708))
    assert len(set(r["table"] for r in fresh)) == 100
    assert sorted(set(int(r["table"]) for r in fresh)) == list(range(40, 140))
    assert collections.Counter(r["J"] for r in fresh) == {"64": 290, "128": 220, "256": 80}
    assert len(set(r["curve"] for r in fresh)) == 20
    assert len(set((r["curve"], r["J"], r["table"]) for r in fresh)) == 590
    geo = {int(r["idx"]): (int(r["curve"]), int(r["J"]), int(r["table"]), int(r["r"]), int(r["lam"])) for r in fresh}

    ckpt = read_csv_text(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8").read())
    assert len(ckpt) == 118
    out_ck = {int(r["idx"]): r for r in read_csv_text(decode_packed("rows_checkpoints_orig118_start0.lzma.b85"))}
    assert len(out_ck) == 118 and sorted(out_ck) == list(range(0, 118))
    ck_fields = ["lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"]
    checks = 0
    mism = []
    for c in ckpt:
        i = int(c["idx"])
        m = out_ck[i]
        assert int(c["J"]) == int(m["J"])
        for f in ck_fields:
            checks += 1
            if int(c[f]) != int(m[f]):
                mism.append([i, f, int(m[f]), int(c[f])])
    assert checks == 708 and not mism, (checks, mism[:5])

    # ---------- 2. source composite from shipped T-2067 rows ----------
    # Source windows were extracted from the shipped S-02659 rows2067.lzma.b85
    # (sha256 9e281b505e0c5d8bc11a42524790e77e0f224eddd31a2fd0150d0d2e95bd04d8; seeds 0=start0, 1=salt205).
    ship = read_csv_text(decode_packed("source_windows_2067.lzma.b85"))
    assert len(ship) == 590
    hm = {0: {}, 1: {}}
    for r in ship:
        i = int(r["idx"])
        assert i in geo
        assert (int(r["curve"]), int(r["J"]), int(r["table"])) == geo[i][:3]
        hm[0][i] = (int(r["seed0_lag2_8m"]) - int(r["seed0_lag2_4m"])) / 4_000_000.0
        hm[1][i] = (int(r["seed1_lag2_8m"]) - int(r["seed1_lag2_4m"])) / 4_000_000.0
    assert sorted(hm[0]) == fresh_idx and sorted(hm[1]) == fresh_idx
    rA = midranks(hm[0])
    rB = midranks(hm[1])
    C = {i: 0.5 * (rA[i] + rB[i]) for i in fresh_idx}

    fz_raw = open(os.path.join(HERE, "frozen_scores.csv"), "rb").read()
    fz_sha = hashlib.sha256(fz_raw).hexdigest()
    want_sha = open(os.path.join(HERE, "frozen_sha256.txt"), "r").read().split()[0]
    assert fz_sha == want_sha, "frozen composite sha256 mismatch"
    fz = read_csv_text(fz_raw.decode("utf-8"))
    assert len(fz) == 590
    for r in fz:
        i = int(r["idx"])
        assert geo[i][:4] == (int(r["curve"]), int(r["J"]), int(r["table"]), geo[i][3])
        assert abs(float(r["hm_start0"]) - hm[0][i]) < 1e-15
        assert abs(float(r["hm_salt205"]) - hm[1][i]) < 1e-15
        assert float(r["rank_start0"]) == rA[i] and float(r["rank_salt205"]) == rB[i]
        assert float(r["C"]) == C[i]
    # Sources are injective enough to rank; sum of ranks sanity.
    assert sum(rA.values()) == sum(rB.values()) == 590 * 591 / 2

    # ---------- 3. target rows ----------
    tgt_rows = read_csv_text(decode_packed("rows_targets207_208.lzma.b85"))
    assert len(tgt_rows) == 1180
    by_salt = collections.defaultdict(dict)
    for r in tgt_rows:
        by_salt[r["salt"]][int(r["idx"])] = r
    assert sorted(by_salt) == ["salt207", "salt208"]
    for s in by_salt:
        assert sorted(by_salt[s]) == fresh_idx
        for i in fresh_idx:
            r = by_salt[s][i]
            cv, J, tab, rr, lam = geo[i]
            assert int(r["J"]) == J
            # monotone cumulative counts within the run
            prev_l = 0
            prev_e = 0
            for lab in ["200k"] + ["%dm" % t for t in range(1, 17)]:
                lv = int(r["lag2_" + lab])
                ev = int(r["esc_" + lab])
                assert lv >= prev_l and ev >= prev_e
                prev_l, prev_e = lv, ev

    # ---------- 4. per-target-salt primary and secondary analysis ----------
    full = {"task": "T-2090", "model": "scalar-class G6 walk (not lab x_can engine); fresh 590 rows only",
            "engine_validation": {"start0_checks": checks, "start0_mismatches": 0, "rows_orig": 118},
            "pre_registration": {"frozen_scores_sha256": fz_sha, "fresh_rows": 590,
                                 "composite": "C=0.5*(rank_590(h_mid_start0)+rank_590(h_mid_salt205)); ascending midranks; computed only from shipped T-2067 seed0/seed1 rows",
                                 "target_salts": {k: hex(v) for k, v in SALTS}},
            "bootstrap": {"reps": REPS, "seed": SEED, "ci": "percentile 2.5/97.5 with linear interpolation",
                          "schemes": {"table": "100 table-id clusters 40..139", "curve": "20 curve clusters"},
                          "rng": "fresh random.Random(20261219) per (salt, scheme); K successive rng.randrange(K) draws per replicate"},
            "salts": {}}

    def lab_of(J, l16):
        prod = J * l16
        if prod > 32_000_000:
            return "deep"
        if prod <= 3_200_000:
            return "clean"
        return "mild"

    summary = {"ok": True, "task": "T-2090", "target_runs": 1180, "fresh_rows_per_salt": 590,
               "engine_start0_checks": checks, "engine_start0_mismatches": 0}
    support_parts = {}
    refute_reasons = []

    for salt_name, salt_hex in SALTS:
        rs = by_salt[salt_name]
        late = {}
        labels = {}
        for i in fresh_idx:
            r = rs[i]
            J = geo[i][1]
            l8 = int(r["lag2_8m"])
            l16 = int(r["lag2_16m"])
            late[i] = (l16 - l8) / 8_000_000.0
            labels[i] = lab_of(J, l16)
        mild_idx = [i for i in fresh_idx if labels[i] == "mild"]
        clean_idx = [i for i in fresh_idx if labels[i] == "clean"]
        deep_idx = [i for i in fresh_idx if labels[i] == "deep"]
        mild_set = set(mild_idx)
        clean_set = set(clean_idx)
        # Row index 0..589 for weighted arrays.
        rows590 = fresh_idx
        ridx = {i: k for k, i in enumerate(rows590)}
        mild_r = [ridx[i] for i in mild_idx]
        clean_r = [ridx[i] for i in clean_idx]
        late_arr = [late[i] for i in rows590]
        score_C = [C[i] for i in rows590]
        score_A = [hm[0][i] for i in rows590]
        score_B = [hm[1][i] for i in rows590]
        families = {"C": make_groups(score_C, mild_r, clean_r),
                    "start0": make_groups(score_A, mild_r, clean_r),
                    "salt205": make_groups(score_B, mild_r, clean_r)}
        ones = [1] * 590
        pt = {}
        for k, g in families.items():
            a, _ = weighted_metrics(g, ones, late_arr, mild_r, clean_r)
            pt[k] = a
        _, hr_pt = weighted_metrics(families["C"], ones, late_arr, mild_r, clean_r)
        best_single = max(pt["start0"], pt["salt205"])
        diff_pt = pt["C"] - best_single

        scheme_res = {}
        for scheme, keyfn in [("table", lambda i: geo[i][2]), ("curve", lambda i: geo[i][0])]:
            clusters = sorted(set(keyfn(i) for i in rows590))
            K = len(clusters)
            cidx = [clusters.index(keyfn(i)) for i in rows590]
            rng = random.Random(SEED)
            aucC, aucA, aucB, diff, diffA, diffB, hrs = [], [], [], [], [], [], []
            for _ in range(REPS):
                mult = [0] * K
                for _k in range(K):
                    mult[rng.randrange(K)] += 1
                w = [mult[cidx[r]] for r in range(590)]
                aC, hr = weighted_metrics(families["C"], w, late_arr, mild_r, clean_r)
                if aC is None:
                    continue
                aA, _ = weighted_metrics(families["start0"], w, late_arr, mild_r, clean_r)
                aB, _ = weighted_metrics(families["salt205"], w, late_arr, mild_r, clean_r)
                aucC.append(aC)
                aucA.append(aA)
                aucB.append(aB)
                diff.append(aC - max(aA, aB))
                diffA.append(aC - aA)
                diffB.append(aC - aB)
                if hr is not None:
                    hrs.append(hr)
            scheme_res[scheme] = {
                "valid_reps_auc": len(aucC), "valid_reps_hr": len(hrs),
                "ci_C": ci(aucC), "ci_start0": ci(aucA), "ci_salt205": ci(aucB),
                "ci_diff_best": ci(diff), "ci_diff_vs_start0": ci(diffA), "ci_diff_vs_salt205": ci(diffB),
                "ci_hr_late": ci(hrs),
            }

        # Pre-stated support/refute evaluation.
        supports_salt = (pt["C"] >= 0.78
                         and scheme_res["table"]["ci_C"][0] > 0.68
                         and scheme_res["curve"]["ci_C"][0] > 0.68
                         and diff_pt >= 0.03
                         and scheme_res["table"]["ci_diff_best"][0] > 0.0
                         and scheme_res["curve"]["ci_diff_best"][0] > 0.0)
        refutes_salt = []
        if pt["C"] < 0.75:
            refutes_salt.append("AUC_C<0.75")
        if scheme_res["table"]["ci_C"][0] <= 0.68:
            refutes_salt.append("table_CI_lower<=0.68")
        if scheme_res["curve"]["ci_C"][0] <= 0.68:
            refutes_salt.append("curve_CI_lower<=0.68")
        if diff_pt < 0.03:
            refutes_salt.append("diff_best<0.03")
        if scheme_res["table"]["ci_diff_best"][0] <= 0.0:
            refutes_salt.append("table_diff_CI_lower<=0")
        if scheme_res["curve"]["ci_diff_best"][0] <= 0.0:
            refutes_salt.append("curve_diff_CI_lower<=0")
        support_parts[salt_name] = supports_salt
        for x in refutes_salt:
            refute_reasons.append(salt_name + ":" + x)

        full["salts"][salt_name] = {
            "start_const_hex": hex(salt_hex),
            "n_mild": len(mild_idx), "n_clean": len(clean_idx), "n_deep": len(deep_idx),
            "auc_C": pt["C"], "auc_start0_cross": pt["start0"], "auc_salt205_cross": pt["salt205"],
            "best_single_auc": best_single, "diff_C_minus_best_single": diff_pt,
            "diff_C_minus_start0": pt["C"] - pt["start0"], "diff_C_minus_salt205": pt["C"] - pt["salt205"],
            "hr_late": hr_pt, "ci_table": {k: v for k, v in scheme_res["table"].items() if k != "valid_reps_auc" and k != "valid_reps_hr"},
            "ci_curve": {k: v for k, v in scheme_res["curve"].items() if k != "valid_reps_auc" and k != "valid_reps_hr"},
            "valid_reps": {"table": [scheme_res["table"]["valid_reps_auc"], scheme_res["table"]["valid_reps_hr"]],
                           "curve": [scheme_res["curve"]["valid_reps_auc"], scheme_res["curve"]["valid_reps_hr"]]},
            "supports_conditions_all_met": supports_salt, "refute_triggers": refutes_salt,
        }

        p = salt_name[-3:]
        summary[p + "_n_mild"] = len(mild_idx)
        summary[p + "_n_clean"] = len(clean_idx)
        summary[p + "_n_deep"] = len(deep_idx)
        summary[p + "_auc_C"] = round(pt["C"], 4)
        summary[p + "_ci_table_C"] = [round(x, 4) for x in scheme_res["table"]["ci_C"]]
        summary[p + "_ci_curve_C"] = [round(x, 4) for x in scheme_res["curve"]["ci_C"]]
        summary[p + "_auc_start0"] = round(pt["start0"], 4)
        summary[p + "_auc_salt205"] = round(pt["salt205"], 4)
        summary[p + "_diff_best"] = round(diff_pt, 4)
        summary[p + "_diff_best_ci_table"] = [round(x, 4) for x in scheme_res["table"]["ci_diff_best"]]
        summary[p + "_diff_best_ci_curve"] = [round(x, 4) for x in scheme_res["curve"]["ci_diff_best"]]
        summary[p + "_hr_late"] = round(hr_pt, 3)
        summary[p + "_hr_ci_table"] = [round(x, 3) for x in scheme_res["table"]["ci_hr_late"]]
        summary[p + "_hr_ci_curve"] = [round(x, 3) for x in scheme_res["curve"]["ci_hr_late"]]
        summary[p + "_supports"] = supports_salt

    if all(support_parts.values()):
        verdict = "supports"
    elif refute_reasons:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    summary["verdict"] = verdict
    full["verdict"] = {
        "outcome": verdict,
        "support_conditions_met_both_salts": all(support_parts.values()),
        "support_by_salt": support_parts,
        "refute_reasons": refute_reasons,
        "rule": "supports iff both target salts have C AUC>=0.78, both table and curve cluster CI lower bounds >0.68, and improvement over the better single-source cross-salt AUC >=0.03 with both paired-bootstrap CI lower bounds >0; refutes if in either target salt C AUC<0.75, either cluster CI lower bound <=0.68, or improvement <0.03 or its CI lower bound <=0",
    }
    full["summary"] = summary
    with open(os.path.join(HERE, "results_t2090.json"), "w", encoding="ascii") as f:
        json.dump(full, f, indent=1, sort_keys=True)
        f.write("\n")
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()
