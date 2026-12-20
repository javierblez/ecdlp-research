#!/usr/bin/env python3
"""Fresh deterministic stdlib verifier for T-2326.

Reads rows_t2326.json and independently re-decodes the four shipped verified
packs as data only (no peer code executed).  Recomputes all strata, deep rows,
detP period histograms, multi-deep table classes, exact (P,m) states, table
deep counts c, state x c membership matrix, rare-locked table census, low-c
state-specific sink probabilities, exact Fisher tests, permutation tests,
table bootstrap and curve-cluster bootstrap confidence intervals.  Prints
compact JSON (<6 KB), writes results_t2326.json.
"""
import base64, collections, json, lzma, math, os, random, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
DEEP = 32_000_000
M16 = 16_000_000
B = 2000
SEED = 20261220
CLASS_NAMES = ["no_deep", "single_P6", "single_rare", "pure_P6", "rare_locked",
               "rare_mixed", "P6_rare_mixed"]
CID = {name: i for i, name in enumerate(CLASS_NAMES)}

PACK_CFG = [
    ("data_pack_t2308.b85", "S-02908/T-2308 J8", "T-2308", "b85z", 8, 6800, 200, 10, 0, 0, 4000),
    ("data_pack_2289.b85", "S-02878/T-2289 J8", "T-2289", "b85z", 8, 5040, 200, 5, 0, 0, 4000),
    ("data_pack_t2311.b85", "S-02913/T-2311 J64", "T-2311", "b85z", 64, 6040, 100, 5, 0, 0, 2000),
    ("data_pack_t2311.b85", "S-02913/T-2311 J8", "T-2311", "b85z", 8, 6140, 100, 5, 0, 2000, 4000),
    ("data_pack_2298.b64", "S-02895/T-2298 J16", "T-2298", "b85xz", 16, 5740, 100, 5, 8, 0, 2000),
    ("data_pack_2298.b64", "S-02895/T-2298 J32", "T-2298", "b85xz", 32, 5840, 100, 5, 8, 2000, 4000),
]


def load_records(fname, kind, offset, lo, hi):
    txt = "".join(open(os.path.join(HERE, fname), encoding="ascii").read().split())
    b = base64.b85decode(txt)
    raw = zlib.decompress(b) if kind == "b85z" else lzma.decompress(b)
    if offset:
        assert raw[:offset] == b"T2298D1\x00"
    body = raw[offset:]
    assert len(body) == 16000
    out = []
    for i in range(4000):
        L = body[4 * i] | (body[4 * i + 1] << 8) | (body[4 * i + 2] << 16)
        out.append((L, body[4 * i + 3]))
    return out[lo:hi]


def classify(periods):
    c = len(periods)
    if c == 0: return "no_deep"
    if c == 1: return "single_P6" if periods[0] == 6 else "single_rare"
    s = set(periods)
    if s == {6}: return "pure_P6"
    if 6 in s: return "P6_rare_mixed"
    if len(s) == 1: return "rare_locked"
    return "rare_mixed"


def fisher1s(a, b, c, d):
    """P(X >= a) hypergeometric for 2x2 [[a,b],[c,d]]."""
    n1 = a + b; n2 = c + d; K = a + c; N = n1 + n2
    hi = min(n1, K); lo = max(0, n1 - (N - K))
    tot = 0; den = math.comb(N, n1)
    for k in range(a, hi + 1):
        tot += math.comb(K, k) * math.comb(N - K, n1 - k)
    return tot / den


def fisher2s(a, b, c, d):
    n1 = a + b; n2 = c + d; K = a + c; N = n1 + n2
    lo = max(0, n1 - (N - K)); hi = min(n1, K); den = math.comb(N, n1)
    def prob(k): return math.comb(K, k) * math.comb(N - K, n1 - k) / den
    po = prob(a)
    return sum(prob(k) for k in range(lo, hi + 1) if prob(k) <= po * (1 + 1e-12))


def pct(xs, q):
    s = sorted(xs)
    return s[int(q * (len(s) - 1))]


def perm_p(group1_size, group2_size, successes, obs_stat, reps=5000, seed=20261220):
    rng = random.Random(seed)
    N = group1_size + group2_size
    ge = 0
    for _ in range(reps):
        pos = set(rng.sample(range(N), successes))
        k1 = sum(1 for i in pos if i < group1_size)
        k2 = successes - k1
        stat = k1 / group1_size - k2 / group2_size
        if stat >= obs_stat - 1e-12: ge += 1
    return (ge + 1) / (reps + 1)


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2326.json"), encoding="ascii"))
    assert rows["task"] == "T-2326" and rows["class_names"] == CLASS_NAMES

    strata = []          # per-stratum dicts with specs
    table_rows = []      # recomputed table rows
    for sid, (fname, label, task, kind, J, base, n_specs, tpc, offset, lo, hi) in enumerate(PACK_CFG):
        recs = load_records(fname, kind, offset, lo, hi)
        assert len(recs) == n_specs * 20
        specs = []
        for si in range(n_specs):
            r = recs[si * 20:(si + 1) * 20]
            assert all(not (J * L > DEEP and det < 6) for L, det in r)
            deep = [(L, det) for L, det in r if J * L > DEEP and det >= 6]
            ps = [det for L, det in deep]
            cls = classify(ps)
            states = [det * 10 + (det * L + M16 - 1) // M16 for L, det in deep]
            table = base + si; curve = (si % (20 * tpc)) // tpc
            specs.append({"sid": sid, "table": table, "curve": curve, "c": len(deep),
                          "cls": cls, "states": states, "ps": ps})
            table_rows.append([sid, table, curve, len(deep), CID[cls], states])
        periods = collections.Counter(p for s in specs for p in s["ps"])
        classes = collections.Counter(s["cls"] for s in specs)
        strata.append({"id": sid, "label": label, "task": task, "J": J, "base": base,
                       "n_tables": n_specs, "n_runs": n_specs * 20, "deep": sum(s["c"] for s in specs),
                       "periods": {str(k): periods[k] for k in sorted(periods)},
                       "classes": {k: classes.get(k, 0) for k in CLASS_NAMES}, "specs": specs})

    # Check shipped rows against fresh recomputation.
    assert rows["tables"] == table_rows
    for st_row, st in zip(rows["strata"], strata):
        for k in ("id", "label", "task", "J", "base", "n_tables", "n_runs", "deep", "periods", "classes"):
            assert st_row[k] == st[k], (k, st_row[k], st[k])

    all_specs = [s for st in strata for s in st["specs"]]
    assert len(strata) == 6 and len(all_specs) == 800
    assert sum(s["c"] for s in all_specs) == 2137
    period_tot = collections.Counter(p for s in all_specs for p in s["ps"])
    assert {str(k): period_tot[k] for k in sorted(period_tot)} == {
        "6": 1573, "7": 426, "8": 77, "9": 31, "10": 16, "11": 8, "12": 5, "14": 1}
    class_tot = collections.Counter(s["cls"] for s in all_specs)
    assert {k: class_tot.get(k, 0) for k in CLASS_NAMES} == {
        "no_deep": 276, "single_P6": 55, "single_rare": 63, "pure_P6": 190,
        "rare_locked": 56, "rare_mixed": 17, "P6_rare_mixed": 143}

    # State x c membership matrix over multi-deep tables (c>=2).
    states = sorted({code for s in all_specs if s["c"] >= 2 for code in s["states"]})
    matrix = {}
    for code in states:
        row = {"c2": 0, "c3": 0, "c4": 0, "c5p": 0, "pureRL": 0, "tables": 0}
        for s in all_specs:
            if s["c"] < 2 or code not in s["states"]: continue
            row["tables"] += 1
            row["c2"] += (s["c"] == 2); row["c3"] += (s["c"] == 3)
            row["c4"] += (s["c"] == 4); row["c5p"] += (s["c"] >= 5)
            row["pureRL"] += (s["cls"] == "rare_locked")
        matrix[code] = row
    assert rows["state_x_c"] == {str(k): matrix[k] for k in sorted(matrix)}
    assert matrix[72] == {"c2": 41, "c3": 26, "c4": 20, "c5p": 75, "pureRL": 56, "tables": 162}
    assert matrix[82] == {"c2": 2, "c3": 9, "c4": 5, "c5p": 9, "pureRL": 0, "tables": 25}
    assert matrix[83] == {"c2": 1, "c3": 3, "c4": 4, "c5p": 19, "pureRL": 0, "tables": 27}
    assert matrix[102] == {"c2": 0, "c3": 0, "c4": 1, "c5p": 4, "pureRL": 0, "tables": 5}
    assert matrix[103] == {"c2": 0, "c3": 0, "c4": 2, "c5p": 7, "pureRL": 0, "tables": 9}
    assert matrix[81] == {"c2": 0, "c3": 1, "c4": 0, "c5p": 1, "pureRL": 0, "tables": 2}
    assert len(states) == 16

    # Rare-locked pure rare tables.
    rl = [s for s in all_specs if s["cls"] == "rare_locked"]
    rl_rows = [[s["sid"], s["table"], s["curve"], s["c"], s["states"]] for s in rl]
    assert rows["rare_locked_tables"] == rl_rows
    assert len(rl) == 56
    assert all(set(s["ps"]) == {7} for s in rl)
    cdist = collections.Counter(s["c"] for s in rl)
    assert cdist == {2: 29, 3: 12, 4: 5, 5: 5, 6: 2, 7: 1, 8: 2}
    strict_p7m2 = sum(1 for s in rl if set(s["states"]) == {72})
    contains_p7m2 = sum(1 for s in rl if 72 in s["states"])
    assert strict_p7m2 == 55 and contains_p7m2 == 56
    mixed_m_p7 = [[strata[s["sid"]]["label"], s["table"], sorted(set(s["states"]))]
                  for s in rl if set(s["states"]) != {72}]
    assert mixed_m_p7 == [["S-02895/T-2298 J16", 5806, [71, 72]]]
    listed_codes = [81, 83, 102, 103]  # P8m1, P8m3, P10m2, P10m3
    listed_rl = sum(1 for s in rl if any(code in s["states"] for code in listed_codes))
    assert listed_rl == 0
    c24 = sum(1 for s in rl if 2 <= s["c"] <= 4)
    c5p = sum(1 for s in rl if s["c"] >= 5)
    assert c24 == 46 and c5p == 10

    # Low-c (c 2..4) state membership and pure-lock probabilities.
    lowc = [s for s in all_specs if 2 <= s["c"] <= 4]
    def group_members(codes):
        sub = [s for s in lowc if any(code in s["states"] for code in codes)]
        k = sum(1 for s in sub if s["cls"] == "rare_locked")
        return sub, len(sub), k
    g72, n72, k72 = group_members([72])
    g82, n82, k82 = group_members([82])
    gns, nns, kns = group_members(listed_codes)
    assert (n72, k72, n82, k82, nns, kns) == (87, 46, 16, 0, 12, 0)
    comp = {}
    for code in listed_codes:
        sub, n, k = group_members([code])
        comp[str(code)] = [k, n]
    assert comp == {"83": [0, 8], "81": [0, 1], "102": [0, 1], "103": [0, 2]}
    # Disjoint-only sensitivity: low-c tables belonging to exactly one of the three groups.
    dis72 = [s for s in lowc if 72 in s["states"] and 82 not in s["states"]
             and not any(c in s["states"] for c in listed_codes)]
    dis82 = [s for s in lowc if 82 in s["states"] and 72 not in s["states"]
             and not any(c in s["states"] for c in listed_codes)]
    disns = [s for s in lowc if any(c in s["states"] for c in listed_codes)
             and 72 not in s["states"] and 82 not in s["states"]]
    dk72 = sum(1 for s in dis72 if s["cls"] == "rare_locked")
    dk82 = sum(1 for s in dis82 if s["cls"] == "rare_locked")
    dkns = sum(1 for s in disns if s["cls"] == "rare_locked")
    dn72, dn82, dnns = len(dis72), len(dis82), len(disns)
    assert (dk72, dn72, dk82, dn82, dkns, dnns) == (46, 81, 0, 10, 0, 10)
    p_dis_82 = fisher1s(dk72, dn72 - dk72, dk82, dn82 - dk82)
    p_dis_ns = fisher1s(dk72, dn72 - dk72, dkns, dnns - dkns)

    p_fish_82 = fisher1s(k72, n72 - k72, k82, n82 - k82)
    p_fish_ns = fisher1s(k72, n72 - k72, kns, nns - kns)
    p_fish2_82 = fisher2s(k72, n72 - k72, k82, n82 - k82)
    p_fish2_ns = fisher2s(k72, n72 - k72, kns, nns - kns)
    assert abs(p_fish_82 - 2.5785339016886573e-05) < 1e-15
    assert abs(p_fish_ns - 0.0002886106041920083) < 1e-15
    obs82 = k72 / n72 - k82 / n82
    obsns = k72 / n72 - kns / nns
    perm82 = perm_p(n72, n82, k72 + k82, obs82, reps=5000, seed=SEED)
    permns = perm_p(n72, nns, k72 + kns, obsns, reps=5000, seed=SEED)

    # Table bootstrap (independent resampling within each group).
    def boot_prob(successes, n, rng):
        return sum(1 for _ in range(n) if rng.randrange(n) < successes) / n
    rng = random.Random(SEED)
    b72, b82, bns = [], [], []
    d82, dns = [], []
    for _ in range(B):
        a = boot_prob(k72, n72, rng); b = boot_prob(k82, n82, rng); c = boot_prob(kns, nns, rng)
        b72.append(a); b82.append(b); bns.append(c); d82.append(a - b); dns.append(a - c)
    tb = {
        "P7m2": [round(pct(b72, 0.025), 4), round(pct(b72, 0.975), 4)],
        "P8m2": [round(pct(b82, 0.025), 4), round(pct(b82, 0.975), 4)],
        "nonsink": [round(pct(bns, 0.025), 4), round(pct(bns, 0.975), 4)],
        "diff_P7m2_P8m2": [round(pct(d82, 0.025), 4), round(pct(d82, 0.975), 4)],
        "diff_P7m2_nonsink": [round(pct(dns, 0.025), 4), round(pct(dns, 0.975), 4)],
    }
    # Table bootstrap for main rare-locked proportions (strict P7m2 only, c2-4).
    rng = random.Random(SEED)
    b_strict, b_c24 = [], []
    for _ in range(B):
        idx = [rng.randrange(56) for _ in range(56)]
        b_strict.append(sum(1 for i in idx if set(rl[i]["states"]) == {72}) / 56)
        b_c24.append(sum(1 for i in idx if 2 <= rl[i]["c"] <= 4) / 56)
    tb["rl_strict_P7m2"] = [round(pct(b_strict, 0.025), 4), round(pct(b_strict, 0.975), 4)]
    tb["rl_c2_4"] = [round(pct(b_c24, 0.025), 4), round(pct(b_c24, 0.975), 4)]

    # Curve-cluster bootstrap: resample 20 curves within each of the 6 strata.
    per_curve = []
    for st in strata:
        curves = [[s for s in st["specs"] if s["curve"] == c] for c in range(20)]
        per_curve.append(curves)
    rng = random.Random(SEED)
    c72, c82, cns, cd82, cdns = [], [], [], [], []
    for _ in range(B):
        picked = []
        for curves in per_curve:
            for _ in range(20):
                picked.extend(curves[rng.randrange(20)])
        # compute group stats over picked low-c tables (duplicates allowed)
        a_n = a_k = b_n = b_k = c_n = c_k = 0
        for s in picked:
            if 2 <= s["c"] <= 4:
                is_rl = (s["cls"] == "rare_locked")
                if 72 in s["states"]:
                    a_n += 1; a_k += is_rl
                if 82 in s["states"]:
                    b_n += 1; b_k += is_rl
                if any(code in s["states"] for code in listed_codes):
                    c_n += 1; c_k += is_rl
        c72.append(a_k / a_n)
        if b_n: c82.append(b_k / b_n); cd82.append(a_k / a_n - b_k / b_n)
        if c_n: cns.append(c_k / c_n); cdns.append(a_k / a_n - c_k / c_n)
    cb = {
        "P7m2": [round(pct(c72, 0.025), 4), round(pct(c72, 0.975), 4)],
        "P8m2": [round(pct(c82, 0.025), 4), round(pct(c82, 0.975), 4)] if c82 else None,
        "nonsink": [round(pct(cns, 0.025), 4), round(pct(cns, 0.975), 4)] if cns else None,
        "diff_P7m2_P8m2": [round(pct(cd82, 0.025), 4), round(pct(cd82, 0.975), 4)] if cd82 else None,
        "diff_P7m2_nonsink": [round(pct(cdns, 0.025), 4), round(pct(cdns, 0.975), 4)] if cdns else None,
        "valid_P8m2": len(c82), "valid_nonsink": len(cns),
    }

    strict_frac = strict_p7m2 / 56
    contains_frac = contains_p7m2 / 56
    c24_frac = c24 / 56
    c5p_frac = c5p / 56
    share_ge80 = contains_frac >= 0.80 and strict_frac >= 0.80
    listed_le1 = listed_rl <= 1
    c24_ge80 = c24_frac >= 0.80
    refuted = (contains_frac < 0.60 and strict_frac < 0.60) or listed_rl >= 2 or c5p_frac > 0.20
    supports = share_ge80 and listed_le1 and c24_ge80 and not refuted
    outcome = "supports" if supports else ("refutes" if refuted else "inconclusive")

    summary = {
        "ok": True, "task": "T-2326", "outcome": outcome,
        "scope": "scalar-class only; data-only; no new runs; no peer code executed; no wall-clock or o(sqrt(r)) claim",
        "packs": [{"label": st["label"], "task": st["task"], "J": st["J"], "tables": st["n_tables"],
                   "runs": st["n_runs"], "deep": st["deep"], "periods": st["periods"],
                   "classes": {k: st["classes"][k] for k in CLASS_NAMES if st["classes"][k]}}
                  for st in strata],
        "totals": {"packs": 4, "strata": 6, "tables": 800, "runs": 16000, "deep": 2137,
                   "periods": {str(k): period_tot[k] for k in sorted(period_tot)},
                   "classes": {k: class_tot.get(k, 0) for k in CLASS_NAMES}},
        "rare_locked": {
            "n": 56, "by_stratum": {st["label"]: sum(1 for s in st["specs"] if s["cls"] == "rare_locked") for st in strata},
            "c_dist": {str(k): cdist[k] for k in sorted(cdist)},
            "c2_4": c24, "c2_4_frac": round(c24_frac, 6),
            "c5_plus": c5p, "c5_plus_frac": round(c5p_frac, 6),
            "pure_P7": "56/56", "strict_P7m2_only": strict_p7m2, "strict_P7m2_frac": round(strict_frac, 6),
            "contains_P7m2": contains_p7m2, "contains_P7m2_frac": round(contains_frac, 6),
            "P7m2_or_P8m2_share": round(contains_frac, 6),
            "mixed_m_P7": mixed_m_p7, "listed_states_pure_locked": listed_rl},
        "state_x_c": [[code, matrix[code]["c2"], matrix[code]["c3"], matrix[code]["c4"],
                       matrix[code]["c5p"], matrix[code]["pureRL"], matrix[code]["tables"]]
                      for code in sorted(matrix)],
        "low_c": {
            "P7m2": [k72, n72, round(k72 / n72, 6)],
            "P8m2": [k82, n82, round(k82 / n82, 6)],
            "nonsink": [kns, nns, round(kns / nns, 6)],
            "nonsink_components": comp},
        "low_c_disjoint": {
            "P7m2": [dk72, dn72, round(dk72 / dn72, 6)],
            "P8m2": [dk82, dn82, round(dk82 / dn82, 6)],
            "nonsink": [dkns, dnns, round(dkns / dnns, 6)],
            "fisher_p1s_P7m2_vs_P8m2": p_dis_82,
            "fisher_p1s_P7m2_vs_nonsink": p_dis_ns},
        "tests": {
            "fisher_p1s_P7m2_vs_P8m2": p_fish_82, "fisher_p2s_P7m2_vs_P8m2": p_fish2_82,
            "fisher_p1s_P7m2_vs_nonsink": p_fish_ns, "fisher_p2s_P7m2_vs_nonsink": p_fish2_ns,
            "perm_p_P7m2_vs_P8m2": perm82, "perm_p_P7m2_vs_nonsink": permns,
            "table_boot95": tb, "curve_boot95": cb},
        "criteria": {"share_ge_80": share_ge80, "listed_le_1": listed_le1, "c2_4_ge_80": c24_ge80,
                     "refute_share_lt_60": (contains_frac < 0.60 and strict_frac < 0.60),
                     "refute_listed_ge_2": listed_rl >= 2, "refute_c5_gt_20": c5p_frac > 0.20},
        "verdict": {"supports": supports, "refuted": refuted, "outcome": outcome},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    with open(os.path.join(HERE, "results_t2326.json"), "w", encoding="ascii", newline="\n") as fh:
        fh.write(out)
    print(out)


if __name__ == "__main__":
    main()
