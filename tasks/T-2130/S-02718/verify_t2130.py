#!/usr/bin/env python3
"""T-2130 stdlib verifier/analyzer (no peer code executed).
Reads: source_windows_2130.lzma.b85 (extracted from shipped S-02659 rows seeds 0/1/2),
       frozen_candidate2130.csv + frozen_candidate2130.sha256 (frozen before salt209/210 runs),
       rows_targets209_210.lzma.b85 (fresh engine output, 590 rows x 2 new salts),
       t2037_s0_checkpoints.csv + rows_checkpoints_orig118_start0.lzma.b85 (708/708 engine validation).
Recomputes frozen pool/P/C/n_src from source windows, checks frozen file sha and every row,
target labels, pool AUCs, cluster bootstraps (2000 reps, seed 20261219), paired P-minus-C CIs,
pre-stated verdict. Prints compact summary JSON (<6 KB)."""
import base64, collections, csv, hashlib, io, json, lzma, math, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
REPS = 2000
SALTS = ["salt209", "salt210"]
SRC_SHA = "9e281b505e0c5d8bc11a42524790e77e0f224eddd31a2fd0150d0d2e95bd04d8"


def dec(name):
    return lzma.decompress(base64.b85decode(open(os.path.join(HERE, name), "rb").read())).decode("ascii")


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def ci(vals):
    v = sorted(x for x in vals if x is not None)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def midranks(mapping):
    order = sorted(mapping.keys(), key=lambda i: mapping[i])
    rk = {}; pos = 0; n = len(order)
    while pos < n:
        end = pos
        while end + 1 < n and mapping[order[end + 1]] == mapping[order[pos]]:
            end += 1
        avg = 0.5 * ((pos + 1) + (end + 1))
        for k in range(pos, end + 1):
            rk[order[k]] = avg
        pos = end + 1
    return rk


def make_groups(score, mild, clean):
    allidx = sorted(mild + clean, key=lambda i: score[i])
    groups = []; i = 0; n = len(allidx)
    ms_set = set(mild); cs_set = set(clean)
    while i < n:
        j = i; s = score[allidx[i]]
        while j + 1 < n and score[allidx[j + 1]] == s:
            j += 1
        ms = [allidx[k] for k in range(i, j + 1) if allidx[k] in ms_set]
        cs = [allidx[k] for k in range(i, j + 1) if allidx[k] in cs_set]
        groups.append((ms, cs)); i = j + 1
    return groups


def wauc(groups, w):
    WM = 0; WC = 0; prefix = 0; num = 0.0
    for ms, cs in groups:
        mg = 0; cg = 0
        for r in ms: mg += w[r]
        for r in cs: cg += w[r]
        if mg:
            num += mg * (prefix + 0.5 * cg); WM += mg
        if cg:
            prefix += cg; WC += cg
    if WM == 0 or WC == 0: return None
    return num / (WM * WC)


def main():
    # ---------- 1. engine checkpoint validation (708/708) ----------
    ck = list(csv.DictReader(open(os.path.join(HERE, "t2037_s0_checkpoints.csv"), encoding="utf-8")))
    outck = {int(r["idx"]): r for r in csv.DictReader(io.StringIO(dec("rows_checkpoints_orig118_start0.lzma.b85")))}
    assert len(ck) == 118 and len(outck) == 118
    checks = 0; mism = 0
    for c in ck:
        m = outck[int(c["idx"])]
        for f in ("lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"):
            checks += 1
            if int(c[f]) != int(m[f]): mism += 1
    assert checks == 708 and mism == 0

    # ---------- 2. recompute frozen pool / P / C / n_src from shipped source windows ----------
    sw = list(csv.DictReader(io.StringIO(dec("source_windows_2130.lzma.b85"))))
    assert len(sw) == 590
    geo = {int(r["idx"]): (int(r["curve"]), int(r["J"]), int(r["table"])) for r in sw}
    FRESH = sorted(geo)
    assert FRESH == list(range(118, 708))
    hm = {0: {}, 1: {}, 2: {}}
    lab = {0: {}, 1: {}, 2: {}}
    for r in sw:
        i = int(r["idx"]); J = geo[i][1]
        for s in (0, 1, 2):
            l4 = int(r["s%d_l4" % s]); l8 = int(r["s%d_l8" % s]); l16 = int(r["s%d_l16" % s])
            hm[s][i] = (l8 - l4) / 4_000_000.0
            prod = J * l16
            lab[s][i] = "deep" if prod > 32_000_000 else ("clean" if prod <= 3_200_000 else "mild")
    rk = {s: midranks(hm[s]) for s in (0, 1, 2)}
    P = {i: rk[0][i] + rk[1][i] + rk[2][i] for i in FRESH}
    C = {i: 0.5 * (rk[0][i] + rk[1][i]) for i in FRESH}
    nsrc = {i: sum(1 for s in (0, 1, 2) if lab[s][i] == "mild") for i in FRESH}
    pool = sorted(i for i in FRESH if nsrc[i] >= 1)
    # check frozen file sha and every row
    fz_raw = open(os.path.join(HERE, "frozen_candidate2130.csv"), "rb").read()
    fz_sha = hashlib.sha256(fz_raw).hexdigest()
    want_sha = open(os.path.join(HERE, "frozen_candidate2130.sha256"), "r").read().split()[0]
    assert fz_sha == want_sha, (fz_sha, want_sha)
    fz = list(csv.DictReader(io.StringIO(fz_raw.decode("utf-8"))))
    assert len(fz) == 590
    for r in fz:
        i = int(r["idx"])
        assert geo[i] == (int(r["curve"]), int(r["J"]), int(r["table"]))
        assert float(r["P"]) == P[i] and float(r["C"]) == C[i] and int(r["n_source_mild"]) == nsrc[i]
        assert int(r["pool"]) == (1 if nsrc[i] >= 1 else 0)
        assert r["label_start0"] == lab[0][i] and r["label_salt205"] == lab[1][i] and r["label_salt206"] == lab[2][i]
        assert abs(float(r["hm_start0"]) - hm[0][i]) < 1e-15 and abs(float(r["hm_salt205"]) - hm[1][i]) < 1e-15 and abs(float(r["hm_salt206"]) - hm[2][i]) < 1e-15
    assert len(pool) == 42

    # ---------- 3. target rows ----------
    tgt = list(csv.DictReader(io.StringIO(dec("rows_targets209_210.lzma.b85"))))
    assert len(tgt) == 1180
    by = collections.defaultdict(dict)
    for r in tgt:
        by[r["salt"]][int(r["idx"])] = r
    assert sorted(by) == SALTS
    for s in SALTS:
        assert sorted(by[s]) == FRESH
        for i in FRESH:
            r = by[s][i]
            assert int(r["J"]) == geo[i][1]
            pl = 0
            for lab_ in ["200k"] + ["%dm" % t for t in range(1, 17)]:
                lv = int(r["lag2_" + lab_]); assert lv >= pl; pl = lv
    # pool index 0..41
    prow = pool
    pidx = {i: k for k, i in enumerate(prow)}
    scoreP = [P[i] for i in prow]; scoreC = [C[i] for i in prow]; scoreN = [nsrc[i] for i in prow]
    famP = None

    def eval_pool(mild_r, clean_r):
        fp = make_groups(scoreP, mild_r, clean_r)
        fc = make_groups(scoreC, mild_r, clean_r)
        fn = make_groups(scoreN, mild_r, clean_r)
        return fp, fc, fn

    summary = {"ok": True, "task": "T-2130", "target_runs": 1180, "fresh_rows": 590, "pool_size": len(pool),
               "engine_start0_checks": checks, "engine_start0_mismatches": 0,
               "frozen_sha256": fz_sha[:16], "source_windows_origin_sha256": SRC_SHA[:16]}
    full = {"task": "T-2130", "model": "scalar-class G6 walk, 44-bit curves, fresh 590 T-2067 rows; no o(sqrt(r)) or wall-clock claim",
            "engine_validation": {"checks": 708, "mismatches": 0},
            "frozen": {"sha256": fz_sha, "pool_size": len(pool), "n_source_mild_hist": dict(collections.Counter(nsrc[i] for i in pool))},
            "bootstrap": {"reps": REPS, "seed": SEED, "schemes": {"table": "100 table-id clusters 40..139", "curve": "20 curve clusters"}},
            "salts": {}}
    support = {}; refute_reasons = []
    ones = [1] * len(prow)
    for salt in SALTS:
        labels = {}
        deep = []; mild = []; clean = []
        for i in pool:
            r = by[salt][i]; J = geo[i][1]
            prod = J * int(r["lag2_16m"])
            l = "deep" if prod > 32_000_000 else ("clean" if prod <= 3_200_000 else "mild")
            labels[i] = l
            if l == "deep": deep.append(i)
            elif l == "mild": mild.append(i)
            else: clean.append(i)
        mild_r = [pidx[i] for i in mild]; clean_r = [pidx[i] for i in clean]
        famP, famC, famN = eval_pool(mild_r, clean_r)
        ptP = wauc(famP, ones); ptC = wauc(famC, ones); ptN = wauc(famN, ones)
        diff_pt = (ptP - ptC) if (ptP is not None and ptC is not None) else None
        schemes = {}
        for scheme, keyfn in [("table", lambda i: geo[i][2]), ("curve", lambda i: geo[i][0])]:
            clusters = sorted(set(keyfn(i) for i in FRESH)); K = len(clusters)
            cidx = {i: clusters.index(keyfn(i)) for i in FRESH}
            row_cidx = [cidx[i] for i in prow]
            rng = random.Random(SEED)
            valsP = []; valsC = []; valsN = []; valsD = []
            for _ in range(REPS):
                mult = [0] * K
                for _k in range(K): mult[rng.randrange(K)] += 1
                w = [mult[c] for c in row_cidx]
                aP = wauc(famP, w); aC = wauc(famC, w); aN = wauc(famN, w)
                if aP is None or aC is None: continue
                valsP.append(aP); valsC.append(aC); valsN.append(aN); valsD.append(aP - aC)
            schemes[scheme] = {"ci_P": ci(valsP), "ci_C": ci(valsC), "ci_n": ci(valsN), "ci_diff": ci(valsD),
                               "valid_reps": len(valsD)}
        # pre-stated rule
        sup = (ptP is not None and ptP >= 0.72 and diff_pt is not None and diff_pt >= 0.05
               and schemes["table"]["ci_diff"][0] is not None and schemes["table"]["ci_diff"][0] > 0
               and schemes["curve"]["ci_diff"][0] is not None and schemes["curve"]["ci_diff"][0] > 0)
        ref = []
        if ptP is None or ptP < 0.65: ref.append("P_AUC<0.65")
        if diff_pt is None or diff_pt < 0.05: ref.append("improvement<0.05")
        if schemes["table"]["ci_diff"][0] is None or schemes["table"]["ci_diff"][0] <= 0: ref.append("table_paired_CI_includes_0")
        if schemes["curve"]["ci_diff"][0] is None or schemes["curve"]["ci_diff"][0] <= 0: ref.append("curve_paired_CI_includes_0")
        support[salt] = sup
        for x in ref: refute_reasons.append(salt + ":" + x)
        full["salts"][salt] = {"n_pool_mild": len(mild), "n_pool_clean": len(clean), "n_pool_deep": len(deep),
            "auc_P": ptP, "auc_C": ptC, "auc_n_source_mild": ptN, "diff_P_minus_C": diff_pt,
            "table": schemes["table"], "curve": schemes["curve"],
            "supports_conditions_all_met": sup, "refute_triggers": ref, "pool_mild_idx": mild, "pool_clean_idx": clean, "pool_deep_idx": deep}
        summary[salt[-3:] + "_mild"] = len(mild); summary[salt[-3:] + "_clean"] = len(clean); summary[salt[-3:] + "_deep"] = len(deep)
        summary[salt[-3:] + "_auc_P"] = None if ptP is None else round(ptP, 4)
        summary[salt[-3:] + "_ci_table_P"] = [None if x is None else round(x, 4) for x in schemes["table"]["ci_P"]]
        summary[salt[-3:] + "_ci_curve_P"] = [None if x is None else round(x, 4) for x in schemes["curve"]["ci_P"]]
        summary[salt[-3:] + "_auc_C"] = None if ptC is None else round(ptC, 4)
        summary[salt[-3:] + "_diff_P_C"] = None if diff_pt is None else round(diff_pt, 4)
        summary[salt[-3:] + "_diff_ci_table"] = [None if x is None else round(x, 4) for x in schemes["table"]["ci_diff"]]
        summary[salt[-3:] + "_diff_ci_curve"] = [None if x is None else round(x, 4) for x in schemes["curve"]["ci_diff"]]
        summary[salt[-3:] + "_auc_nsrc"] = None if ptN is None else round(ptN, 4)
        summary[salt[-3:] + "_supports"] = sup
        summary[salt[-3:] + "_refute_n"] = len(ref)
    if all(support.values()):
        verdict = "supports"
    elif refute_reasons:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    summary["verdict"] = verdict
    full["verdict"] = {"outcome": verdict, "support_by_salt": support, "refute_reasons": refute_reasons,
        "rule": "supports iff both target salts have pool P AUC>=0.72 and P-minus-C improvement>=0.05 with paired-bootstrap CI lower bound >0 (table and curve); refuted if either target salt has P AUC<0.65, improvement<0.05, or a paired-bootstrap CI includes 0"}
    full["summary"] = summary
    s = json.dumps(full, separators=(",", ":"), sort_keys=True)
    open(os.path.join(HERE, "results_t2130.json"), "w", encoding="ascii").write(s + "\n")
    out = json.dumps(summary, separators=(",", ":"))
    assert len(out) < 6000, len(out)
    print(out)


if __name__ == "__main__":
    main()
