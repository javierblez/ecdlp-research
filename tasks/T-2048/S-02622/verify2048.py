# T-2048 stdlib-only verifier.
# Reads inputs2048.tsv and rows2048.csv from its own directory; validates all 354
# scalar-class G6 trajectories (118 selections x seeds 0, 1, 2), checks 708 S-02599
# start0 checkpoints and the exact 236-row S-02609 SHA-256 digest, runs a fresh
# pure-Python 200k-step walk spot-check on 3 representative rows x 3 seeds, freezes
# seed-0 and seed-1 labels without seed-2 information, and recomputes all seed-2
# AUCs, cluster-bootstrap CIs (B=2000), h_late hazard ratios, threshold confusions
# at 0.001562, secondary q_mid AUCs, 3-seed phenotype transitions, and verdict flags.
import collections
import csv
import hashlib
import json
import math
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
BOOT_SEED = 20261219
B_BOOT = 2000
FIXED_THR = 0.001562
S02609_SHA256 = "f65dab699c36db48532c83194999e80527b093a489572e919dea622fffedb85f"
S02609_COLS = [
    "idx", "seed", "label", "group", "curve", "J", "table", "r", "lam",
    "lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_8m", "esc_8m",
    "lag2_16m", "esc_16m", "a_eff_4m", "a_eff_8m", "a_eff_16m",
    "lag2_w0", "lag2_w1", "lag2_w2", "lag2_w3", "lag2_w4", "lag2_w5", "lag2_w6", "lag2_w7",
    "lag2_w8", "lag2_w9", "lag2_w10", "lag2_w11", "lag2_w12", "lag2_w13", "lag2_w14", "lag2_w15",
    "esc_w0", "esc_w1", "esc_w2", "esc_w3", "esc_w4", "esc_w5", "esc_w6", "esc_w7",
    "esc_w8", "esc_w9", "esc_w10", "esc_w11", "esc_w12", "esc_w13", "esc_w14", "esc_w15",
    "g_min", "g_p10", "g_p25", "g_p50", "g_p75", "g_p90", "g_p95", "g_p99", "g_max", "g_mean",
    "g_cluster_max_J", "g_short_count", "detP_le12", "detS_le12", "detP_13_64", "detS_13_64",
    "detP_any", "detS_any",
]

# Walk constants for independent Python start-state and 200k-step spot-checks.
M1 = 0x9e3779b97f4a7c15
M2 = 0xd1b54a32d192ed03
M3 = 0x94d049bb133111eb
M4 = 0xbf58476d1ce4e5b9
M5 = 0xdb4f0b9175ae2165
M6 = 0xa0761d6478bd642f
MASK64 = (1 << 64) - 1
CA_CONST = 0x63615f73656564
CB_CONST = 0x63625f73656564
START_CONSTS = {0: 0x5354415254, 1: 0x53414c545f323032, 2: 0x53414c545f323034}


def rotl64(x, k):
    return ((x << k) | (x >> (64 - k))) & MASK64


def mix64(z):
    z = (z + M1) & MASK64
    z = ((z ^ (z >> 30)) * M4) & MASK64
    z = ((z ^ (z >> 27)) * M3) & MASK64
    return (z ^ (z >> 31)) & MASK64


def canon_mu6(s, r, lam, lam2):
    m = 0 if s == 0 else (s if s < r - s else r - s)
    a = (s * lam) % r
    if a:
        v = a if a < r - a else r - a
        if v < m:
            m = v
    b = (s * lam2) % r
    if b:
        v = b if b < r - b else r - b
        if v < m:
            m = v
    return m


def make_table_and_start(curve, J, table, r, lam, seed):
    lam2 = (lam * lam) % r
    base = (
        19562026
        ^ (((curve + 1) * M1) & MASK64)
        ^ ((J * M2) & MASK64)
        ^ (((table + 1) * M3) & MASK64)
    ) & MASK64
    ca = mix64(base ^ CA_CONST)
    cb = mix64(rotl64(base, 23) ^ CB_CONST)
    offs = []
    for jj in range(J):
        h1 = mix64(ca ^ (((jj + 1) * M5) & MASK64))
        h2 = mix64(cb ^ (((jj + 1) * M6) & MASK64))
        v = (h1 ^ h2) % r
        offs.append(v if v else 1)
    s0raw = mix64(ca ^ rotl64(cb, 17) ^ START_CONSTS[seed])
    s = 1 + (s0raw % (r - 1))
    state = canon_mu6(s, r, lam, lam2)
    return lam2, offs, state


def spot_check_200k(row):
    r, lam, J = row["r"], row["lam"], row["J"]
    jmask = J - 1
    lam2, offs, state = make_table_and_start(
        row["curve"], J, row["table"], r, lam, row["seed"]
    )
    start_state = state
    hist = []
    last_idx = 0
    lag2 = 0
    esc = 0
    for _ in range(200000):
        found = 0
        lim = len(hist)
        for l in range(2, lim + 1):
            if hist[l - 1] == state:
                found = l
                break
        if found:
            idx = (last_idx + 1) & jmask
            esc += 1
            if found == 2:
                lag2 += 1
            hist = [state]
        else:
            idx = mix64(state) & jmask
            hist.insert(0, state)
            if len(hist) > 12:
                hist.pop()
        sm = state + offs[idx]
        if sm >= r:
            sm -= r
        state = canon_mu6(sm, r, lam, lam2)
        last_idx = idx
    return start_state, lag2, esc


def outcome_of(a16):
    if a16 < 0.5:
        return "deep"
    if a16 < 5.0:
        return "persistent_mild"
    return "clean"


def load_data():
    inp_path = os.path.join(HERE, "inputs2048.tsv")
    rows_path = os.path.join(HERE, "rows2048.csv")
    with open(inp_path, encoding="ascii") as f:
        inp = list(csv.DictReader(f))
    with open(rows_path, encoding="ascii") as f:
        raw_rows = list(csv.DictReader(f))

    # Compute exact SHA-256 of seed 0 & 1 columns matching S-02609 rows2037.csv
    h = hashlib.sha256()
    for rr in raw_rows:
        if int(rr["seed"]) in (0, 1):
            line = ",".join(rr[c] for c in S02609_COLS) + "\n"
            h.update(line.encode("ascii"))
    s02609_sha = h.hexdigest()

    rows = []
    for rr in raw_rows:
        d = {}
        for k, v in rr.items():
            if k in ("label", "group"):
                d[k] = v
            elif k in ("a_eff_4m", "a_eff_8m", "a_eff_16m", "g_mean"):
                d[k] = float(v)
            else:
                d[k] = int(v)
        d["h_mid"] = (d["lag2_8m"] - d["lag2_4m"]) / 4e6
        d["h_late"] = (d["lag2_16m"] - d["lag2_8m"]) / 8e6
        d["q_mid"] = (d["lag2_8m"] - d["lag2_4m"]) / max(1, d["esc_8m"] - d["esc_4m"])
        d["q_late"] = (d["lag2_16m"] - d["lag2_8m"]) / max(1, d["esc_16m"] - d["esc_8m"])
        d["outcome"] = outcome_of(d["a_eff_16m"])
        rows.append(d)
    return inp, rows, s02609_sha


def validate(inp, rows, s02609_sha):
    assert len(inp) == 118, len(inp)
    groups = collections.Counter(r["group"] for r in inp)
    assert groups == {"persistent_mild": 56, "clean": 59, "mild_clean": 3}, groups
    assert len(rows) == 354, len(rows)
    assert collections.Counter(r["seed"] for r in rows) == {0: 118, 1: 118, 2: 118}
    assert s02609_sha == S02609_SHA256, (s02609_sha, S02609_SHA256)

    inp_by = {int(r["idx"]): r for r in inp}
    by_is = {(r["idx"], r["seed"]): r for r in rows}
    start0_checks = 0
    start0_mism = 0

    for r in rows:
        base = inp_by[r["idx"]]
        assert r["r"] == int(base["r"]) and r["lam"] == int(base["lam"])
        assert (r["lam"] * r["lam"] + r["lam"] + 1) % r["r"] == 0
        assert r["curve"] == int(base["curve"]) and r["J"] == int(base["J"]) and r["table"] == int(base["table"])
        assert r["group"] == base["group"] and r["label"] == base["label"]
        # Recompute canonical start state independently in Python for every row
        _, _, expected_st = make_table_and_start(r["curve"], r["J"], r["table"], r["r"], r["lam"], r["seed"])
        assert r["start_state"] == expected_st and expected_st != 0

        assert abs(r["a_eff_16m"] - 16e6 / (r["J"] * r["lag2_16m"])) < 1e-4
        assert abs(r["a_eff_8m"] - 8e6 / (r["J"] * r["lag2_8m"])) < 1e-4
        assert abs(r["a_eff_4m"] - 4e6 / (r["J"] * r["lag2_4m"])) < 1e-4
        l2 = [r["lag2_w%d" % i] for i in range(16)]
        ew = [r["esc_w%d" % i] for i in range(16)]
        assert all(x >= 0 for x in l2 + ew)
        assert sum(l2) == r["lag2_16m"] and sum(ew) == r["esc_16m"]
        assert sum(l2[:4]) == r["lag2_4m"] and sum(ew[:4]) == r["esc_4m"]
        assert sum(l2[:8]) == r["lag2_8m"] and sum(ew[:8]) == r["esc_8m"]
        assert all(l2[i] <= ew[i] for i in range(16))
        qs = [r["g_min"], r["g_p10"], r["g_p25"], r["g_p50"], r["g_p75"], r["g_p90"], r["g_p95"], r["g_p99"], r["g_max"]]
        assert all(qs[i] <= qs[i + 1] for i in range(len(qs) - 1)) and r["g_mean"] > 0
        assert r["g_short_count"] <= r["esc_16m"] - 1 and r["g_cluster_max_J"] <= r["g_short_count"]
        assert 0 <= r["detP_le12"] <= 12 and (r["detP_13_64"] == 0 or 13 <= r["detP_13_64"] <= 64)
        assert r["detP_any"] == (r["detP_le12"] or r["detP_13_64"] or 0)
        if r["detP_any"] > 0:
            assert r["detS_any"] > 0
        if r["seed"] == 0:
            for f in ("lag2_200k", "esc_200k", "lag2_4m", "esc_4m", "lag2_16m", "esc_16m"):
                start0_checks += 1
                if r[f] != int(base["shipped_" + f]):
                    start0_mism += 1

    assert start0_mism == 0 and start0_checks == 708

    # Verify pairwise distinct start states across seeds 0, 1, 2 for all 118 selections
    distinct_starts = 0
    for idx in range(118):
        sts = {by_is[(idx, s)]["start_state"] for s in (0, 1, 2)}
        if len(sts) == 3:
            distinct_starts += 1
    assert distinct_starts == 118

    # Pure-Python 200k-step spot-check on 3 representative rows (J=64, 128, 256) x 3 seeds
    spot_ok = 0
    for idx in (0, 38, 55):
        for s in (0, 1, 2):
            row = by_is[(idx, s)]
            st, l2, es = spot_check_200k(row)
            assert st == row["start_state"] and l2 == row["lag2_200k"] and es == row["esc_200k"]
            spot_ok += 1
    assert spot_ok == 9
    return start0_checks, start0_mism, distinct_starts, spot_ok


def auc_pairs(pairs):
    pairs = [(s, y) for s, y in pairs if y is not None]
    n1 = sum(y for _, y in pairs)
    n0 = len(pairs) - n1
    if n1 == 0 or n0 == 0:
        return None
    pairs.sort(key=lambda x: x[0])
    n = len(pairs)
    ranksum = 0.0
    i = 0
    while i < n:
        j = i
        while j < n and pairs[j][0] == pairs[i][0]:
            j += 1
        avg = (i + j - 1) / 2.0 + 1.0
        for k in range(i, j):
            if pairs[k][1] == 1:
                ranksum += avg
        i = j
    return (ranksum - n1 * (n1 + 1) / 2.0) / (n1 * n0)


def boot_ci(data, statfn, cluster_key, B=B_BOOT):
    rng = random.Random(BOOT_SEED)
    clusters = sorted({r[cluster_key] for r in data})
    groups = {c: [r for r in data if r[cluster_key] == c] for c in clusters}
    vals = []
    for _ in range(B):
        samp = []
        for _ in range(len(clusters)):
            samp.extend(groups[rng.choice(clusters)])
        v = statfn(samp)
        if v is not None and math.isfinite(v):
            vals.append(v)
    vals.sort()
    n = len(vals)
    assert n >= B // 2, (n, B)
    return [vals[int(0.025 * n)], vals[int(0.975 * n)]]


def hr_stat(samp, lf, key="h_late"):
    pos = [r[key] for r in samp if lf(r) == 1]
    neg = [r[key] for r in samp if lf(r) == 0]
    if not pos or not neg:
        return None
    m0 = sum(neg) / len(neg)
    return (sum(pos) / len(pos)) / m0 if m0 > 0 else None


def confusion(data, lf, thr=FIXED_THR):
    tp = fn = fp = tn = 0
    for r in data:
        y = lf(r)
        if y is None:
            continue
        pred = 1 if r["h_mid"] >= thr else 0
        if y == 1 and pred == 1:
            tp += 1
        elif y == 1:
            fn += 1
        elif pred == 1:
            fp += 1
        else:
            tn += 1
    return [tp, fn, fp, tn]


def pct95(vals):
    s = sorted(vals)
    return s[math.ceil(0.95 * len(s)) - 1]


def evaluate_view(name, data, lf):
    sub = [r for r in data if lf(r) is not None]
    n_pos = sum(1 for r in sub if lf(r) == 1)
    n_neg = sum(1 for r in sub if lf(r) == 0)
    auc = auc_pairs([(r["h_mid"], lf(r)) for r in sub])
    ci_tab = boot_ci(data, lambda s: auc_pairs([(r["h_mid"], lf(r)) for r in s]), "table")
    ci_cur = boot_ci(data, lambda s: auc_pairs([(r["h_mid"], lf(r)) for r in s]), "curve")
    ci_row = boot_ci(sub, lambda s: auc_pairs([(r["h_mid"], lf(r)) for r in s]), "idx")
    q_auc = auc_pairs([(r["q_mid"], lf(r)) for r in sub])
    hr = hr_stat(data, lf)
    hr_tab = boot_ci(data, lambda s: hr_stat(s, lf), "table")
    hr_cur = boot_ci(data, lambda s: hr_stat(s, lf), "curve")
    conf = confusion(sub, lf, FIXED_THR)
    print(
        "VIEW %-22s n=%d/%d h_mid_AUC=%.4f tabCI=[%.4f,%.4f] curCI=[%.4f,%.4f] "
        "rowCI=[%.4f,%.4f] q_mid_AUC=%.4f h_late_HR=%.3f tabCI=[%.3f,%.3f] curCI=[%.3f,%.3f] conf=%s"
        % (
            name, n_pos, n_neg, auc, ci_tab[0], ci_tab[1], ci_cur[0], ci_cur[1],
            ci_row[0], ci_row[1], q_auc, hr, hr_tab[0], hr_tab[1], hr_cur[0], hr_cur[1], conf,
        )
    )
    return {
        "n_pos": n_pos,
        "n_neg": n_neg,
        "auc": round(auc, 4),
        "ci_table": [round(x, 4) for x in ci_tab],
        "ci_curve": [round(x, 4) for x in ci_cur],
        "ci_row": [round(x, 4) for x in ci_row],
        "q_mid_auc": round(q_auc, 4),
        "hr_late": round(hr, 3),
        "hr_ci_table": [round(x, 3) for x in hr_tab],
        "hr_ci_curve": [round(x, 3) for x in hr_cur],
        "conf_001562": conf,
    }


def main():
    inp, rows, s02609_sha = load_data()
    s0_checks, s0_mism, distinct_starts, spot_ok = validate(inp, rows, s02609_sha)

    # Segregate seeds strictly before constructing frozen prospective label maps.
    s0_by_idx = {r["idx"]: r for r in rows if r["seed"] == 0}
    s1_by_idx = {r["idx"]: r for r in rows if r["seed"] == 1}
    s2_all = [r for r in rows if r["seed"] == 2]
    s2_115 = [r for r in s2_all if r["group"] in ("persistent_mild", "clean")]

    # Freeze label maps from seed-0 and seed-1 outcomes ONLY (zero seed-2 data used).
    frozen_s0_outcome = {idx: r["outcome"] for idx, r in s0_by_idx.items()}
    frozen_s1_outcome = {idx: r["outcome"] for idx, r in s1_by_idx.items()}

    # Confirm exact frozen seed-1 counts on 115 fixed rows: 46 persistent_mild, 68 clean, 1 deep.
    c_s1_115 = collections.Counter(
        frozen_s1_outcome[idx] for idx in range(118)
        if s0_by_idx[idx]["group"] in ("persistent_mild", "clean")
    )
    assert c_s1_115 == {"persistent_mild": 46, "clean": 68, "deep": 1}, c_s1_115

    # Verify start0 Youden-J threshold reproduces fixed 0.001562.
    s0_115 = [s0_by_idx[idx] for idx in range(118) if s0_by_idx[idx]["group"] in ("persistent_mild", "clean")]
    tr = [(r["h_mid"], 1 if r["group"] == "persistent_mild" else 0) for r in s0_115]
    uniq = sorted({s for s, _ in tr})
    cands = [(uniq[i] + uniq[i + 1]) / 2.0 for i in range(len(uniq) - 1)]

    def youden(t):
        tp = sum(1 for s, y in tr if y == 1 and s >= t)
        fn = sum(1 for s, y in tr if y == 1 and s < t)
        fp = sum(1 for s, y in tr if y == 0 and s >= t)
        tn = sum(1 for s, y in tr if y == 0 and s < t)
        return tp / (tp + fn) - fp / (fp + tn)

    thr_start0 = max(cands, key=lambda t: (youden(t), -abs(t)))
    assert abs(thr_start0 - FIXED_THR) < 1e-12, thr_start0

    # Label functions (prospective frozen maps use idx lookup into s0/s1 ONLY).
    def lf_s1_frozen(r):
        o = frozen_s1_outcome[r["idx"]]
        return 1 if o == "persistent_mild" else (0 if o == "clean" else None)

    def lf_s0_fixed(r):
        return 1 if r["group"] == "persistent_mild" else (0 if r["group"] == "clean" else None)

    def lf_s0_outcome(r):
        o = frozen_s0_outcome[r["idx"]]
        return 1 if o == "persistent_mild" else (0 if o == "clean" else None)

    def lf_s0_initial(r):
        return 1 if r["label"] == "mild" else 0

    def lf_s2_concurrent(r):
        o = r["outcome"]
        return 1 if o == "persistent_mild" else (0 if o == "clean" else None)

    # Confirm exact S-02609 seed-0 and seed-1 reference AUCs from our fresh C11 rows.
    s1_115 = [s1_by_idx[idx] for idx in range(118) if s0_by_idx[idx]["group"] in ("persistent_mild", "clean")]
    s0_ref_auc = round(auc_pairs([(r["h_mid"], lf_s0_fixed(r)) for r in s0_115]), 4)
    s1_fixed_ref_auc = round(auc_pairs([(r["h_mid"], lf_s0_fixed(r)) for r in s1_115]), 4)
    s1_outcome_ref_auc = round(auc_pairs([(r["h_mid"], lf_s1_frozen(r)) for r in s1_115]), 4)
    assert s0_ref_auc == 0.8341 and s1_fixed_ref_auc == 0.7355 and s1_outcome_ref_auc == 0.8555

    print(
        "VALIDATED rows=354 start0_checks=%d/708 mism=%d s02609_sha256_match=True "
        "distinct_starts=%d/118 py200k_spot=%d/9 thr_start0=%.6f"
        % (s0_checks, s0_mism, distinct_starts, spot_ok, thr_start0)
    )

    # Evaluate primary, secondary prospective, and non-prospective diagnostic views on seed 2.
    views = {}
    views["primary_s1_115"] = evaluate_view("primary_s1_115", s2_115, lf_s1_frozen)
    views["fixed_s0_56_59"] = evaluate_view("fixed_s0_56_59", s2_115, lf_s0_fixed)
    views["s1_outcome_118"] = evaluate_view("s1_outcome_118", s2_all, lf_s1_frozen)
    views["s0_outcome_118"] = evaluate_view("s0_outcome_118", s2_all, lf_s0_outcome)
    views["s0_initial_118"] = evaluate_view("s0_initial_118", s2_all, lf_s0_initial)
    views["concurrent_s2_115"] = evaluate_view("concurrent_s2_115", s2_115, lf_s2_concurrent)
    views["concurrent_s2_118"] = evaluate_view("concurrent_s2_118", s2_all, lf_s2_concurrent)

    # 3-seed phenotype transition matrices (seed0 -> seed1 -> seed2).
    abbr = {"persistent_mild": "M", "clean": "C", "deep": "D"}
    trans_115 = collections.Counter()
    trans_118 = collections.Counter()
    pair_s1_s2_115 = collections.Counter()
    for r in s2_all:
        idx = r["idx"]
        o0 = frozen_s0_outcome[idx]
        o1 = frozen_s1_outcome[idx]
        o2 = r["outcome"]
        key = "%s->%s->%s" % (abbr[o0], abbr[o1], abbr[o2])
        trans_118[key] += 1
        if r["group"] in ("persistent_mild", "clean"):
            trans_115[key] += 1
            pair_s1_s2_115["%s->%s" % (abbr[o1], abbr[o2])] += 1

    print("TRANS_115", json.dumps(dict(sorted(trans_115.items())), separators=(",", ":")))
    print("TRANS_118", json.dumps(dict(sorted(trans_118.items())), separators=(",", ":")))
    print("PAIR_S1_S2_115", json.dumps(dict(sorted(pair_s1_s2_115.items())), separators=(",", ":")))

    # Mechanistic sensitivities: HR excluding the 2 new seed-2 deep flips, curves 0..15, per-J & J*h_mid.
    s2_115_nodeep = [r for r in s2_115 if r["outcome"] != "deep"]
    hr_nodeep = hr_stat(s2_115_nodeep, lf_s1_frozen)
    hr_nodeep_tab = boot_ci(s2_115_nodeep, lambda s: hr_stat(s, lf_s1_frozen), "table")
    hr_nodeep_cur = boot_ci(s2_115_nodeep, lambda s: hr_stat(s, lf_s1_frozen), "curve")
    c16_s2 = [r for r in s2_115 if r["curve"] <= 15]
    c16_primary_auc = round(auc_pairs([(r["h_mid"], lf_s1_frozen(r)) for r in c16_s2]), 4)
    c16_fixed_auc = round(auc_pairs([(r["h_mid"], lf_s0_fixed(r)) for r in c16_s2]), 4)
    c16_conc_auc = round(auc_pairs([(r["h_mid"], lf_s2_concurrent(r)) for r in c16_s2]), 4)
    per_j_primary = {
        str(J): round(auc_pairs([(r["h_mid"], lf_s1_frozen(r)) for r in s2_115 if r["J"] == J]), 4)
        for J in (64, 128, 256)
    }
    jh_mid_prosp = round(auc_pairs([(r["J"] * r["h_mid"], lf_s1_frozen(r)) for r in s2_115]), 4)
    jh_mid_conc = round(auc_pairs([(r["J"] * r["h_mid"], lf_s2_concurrent(r)) for r in s2_115]), 4)

    # Gap-cluster exceedance on seed 2 (primary frozen seed-1 labels).
    gap_exc = 0
    for J in (64, 128, 256):
        cln = [r["g_cluster_max_J"] for r in s2_115 if r["J"] == J and lf_s1_frozen(r) == 0]
        q95 = pct95(cln)
        gap_exc += sum(1 for r in s2_115 if r["J"] == J and lf_s1_frozen(r) == 1 and r["g_cluster_max_J"] > q95)

    print(
        "SENS hr_nodeep=%.3f tabCI=[%.3f,%.3f] curCI=[%.3f,%.3f] curves0_15=(%.4f,%.4f,%.4f) "
        "perJ=%s Jh_mid=(%.4f,%.4f) gap_exc=%d/46"
        % (
            hr_nodeep, hr_nodeep_tab[0], hr_nodeep_tab[1], hr_nodeep_cur[0], hr_nodeep_cur[1],
            c16_primary_auc, c16_fixed_auc, c16_conc_auc,
            json.dumps(per_j_primary, separators=(",", ":")), jh_mid_prosp, jh_mid_conc, gap_exc,
        )
    )

    # Pre-registered falsifiable verdict rules for T-2048 primary test.
    p = views["primary_s1_115"]
    ci_t_lo, ci_t_hi = p["ci_table"]
    ci_c_lo, ci_c_hi = p["ci_curve"]
    hr_t_lo, hr_t_hi = p["hr_ci_table"]
    hr_c_lo, hr_c_hi = p["hr_ci_curve"]

    auc_ci_includes_07 = (ci_t_lo <= 0.7 <= ci_t_hi) or (ci_c_lo <= 0.7 <= ci_c_hi)
    auc_ci_below_or_incl_07 = (ci_t_lo <= 0.7) or (ci_c_lo <= 0.7)
    hr_ci_includes_1 = (hr_t_lo <= 1.0 <= hr_t_hi) or (hr_c_lo <= 1.0 <= hr_c_hi) or (hr_t_lo <= 1.0) or (hr_c_lo <= 1.0)

    supports_flag = bool(
        p["auc"] >= 0.8 and ci_t_lo > 0.7 and ci_c_lo > 0.7 and hr_t_lo > 1.0 and hr_c_lo > 1.0
    )
    refutes_flag = bool(auc_ci_includes_07 or auc_ci_below_or_incl_07 or hr_ci_includes_1)
    verdict = "supports" if supports_flag else ("refutes" if refutes_flag else "inconclusive")

    print(
        "VERDICT primary=%s supports=%s refutes=%s auc_ci_includes_0_7=%s hr_ci_includes_1=%s"
        % (verdict, supports_flag, refutes_flag, auc_ci_includes_07, hr_ci_includes_1)
    )

    # Compact final JSON object (< 6 KB) on the last stdout line.
    final = {
        "ok": True,
        "task": "T-2048",
        "rows": len(rows),
        "salt2_const": "0x53414c545f323034",
        "start0_checks": s0_checks,
        "start0_mismatches": s0_mism,
        "s02609_sha256_match": True,
        "distinct_starts": distinct_starts,
        "py200k_spot_matches": spot_ok,
        "ref_aucs_s02609": {
            "start0": s0_ref_auc,
            "seed1_fixed": s1_fixed_ref_auc,
            "seed1_outcome": s1_outcome_ref_auc,
        },
        "threshold": FIXED_THR,
        "primary_s1_115": p,
        "fixed_s0_56_59": views["fixed_s0_56_59"],
        "s1_outcome_118": views["s1_outcome_118"],
        "s0_outcome_118": views["s0_outcome_118"],
        "s0_initial_118": views["s0_initial_118"],
        "concurrent_s2_115": views["concurrent_s2_115"],
        "concurrent_s2_118": views["concurrent_s2_118"],
        "transitions_115": dict(sorted(trans_115.items())),
        "transitions_118": dict(sorted(trans_118.items())),
        "hr_primary_excl_s2_deep": {
            "ratio": round(hr_nodeep, 3),
            "ci_table": [round(x, 3) for x in hr_nodeep_tab],
            "ci_curve": [round(x, 3) for x in hr_nodeep_cur],
        },
        "curves0_15_auc": {
            "primary_s1_115": c16_primary_auc,
            "fixed_s0_56_59": c16_fixed_auc,
            "concurrent_s2_115": c16_conc_auc,
        },
        "diag_per_J_primary_auc": per_j_primary,
        "diag_Jh_mid_auc": {"prospective_s1_115": jh_mid_prosp, "concurrent_s2_115": jh_mid_conc},
        "gap_exceed_primary": [gap_exc, 46],
        "flags": {
            "supports": supports_flag,
            "refutes": refutes_flag,
            "auc_ci_includes_0_7": auc_ci_includes_07,
            "hr_ci_includes_1": hr_ci_includes_1,
        },
        "verdict": verdict,
    }
    out_line = json.dumps(final, separators=(",", ":"))
    assert len(out_line.encode("utf-8")) < 6144, len(out_line)
    print(out_line)


if __name__ == "__main__":
    main()
