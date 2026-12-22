#!/usr/bin/env python3
"""T-4621 verifier (pure stdlib): is the search-to-random ratio a function of log(r)/m alone?

Inputs:
  runs_t4621.jsonl  the search runs of the six cells (20 runs each, search_t3592.py unchanged)
  runs_t3592.jsonl  the verified T-3592 runs; the 40 runs of the two shared cells must be identical
  runs_rep_t4621.jsonl (optional) exploratory replicate: 20 further runs per cell (run indices
                    20 to 39); reported apart from the verdict as a noise scale

The verifier regenerates the 300 uniform random baseline sets of every cell from the published
seed rule, computes their M^2 from scratch, checks every search run (m-subset of Z/rZ, exactly
20000 evaluations, M^2 recomputed from scratch), and forms per cell the ratio
(median best M^2 of the 20 search runs) / (median M^2 of the 300 random sets).
Rule: supports if all three pair differences are <= 0.04; refutes if at least two are > 0.08;
otherwise inconclusive.
"""
import json
import math
import random
import time

CELLS = [(4093, 8), (4093, 12), (4093, 16), (16363, 9), (16363, 14), (16363, 19)]
PAIRS = [((16363, 19), (4093, 16)), ((16363, 14), (4093, 12)), ((16363, 9), (4093, 8))]
T3592_CELLS = [(4093, 8), (4093, 16)]
RUNS = 20
BASELINE = 300
BUDGET = 20000


def m2_from_scratch(r, m, S, tab):
    half = (r - 1) // 2
    best = 0.0
    for k in range(1, half + 1):
        acc = 0j
        for a in S:
            acc += tab[(k * a) % r]
        v = acc.real * acc.real + acc.imag * acc.imag
        if v > best:
            best = v
    return best / (m * m)


def baseline_sets(r, m):
    """The 300 uniform random sets of a cell, from the published seed rule of T-3592."""
    return [random.Random((r * 1000003 + m) * 7919 + 1000003 + i).sample(range(r), m) for i in range(BASELINE)]


def bootstrap_median_ci(vals, reps=2000, seed=7):
    rng = random.Random(seed)
    meds = sorted(sorted(rng.choices(vals, k=len(vals)))[len(vals) // 2] for _ in range(reps))
    return meds[int(0.025 * reps)], meds[int(0.975 * reps)]


def median20(vals):
    """Median of 20 values: mean of the 10th and the 11th."""
    s = sorted(vals)
    return 0.5 * (s[9] + s[10])


def load(name):
    return [json.loads(l) for l in open(name) if l.strip()]


def check_run(d, r, m, tab):
    """Check one search run and return its M^2 recomputed from scratch."""
    S = d["best_set"]
    assert len(S) == m and len(set(S)) == m and all(0 <= x < r for x in S), (r, m, d["run"])
    assert d["evaluations"] == BUDGET, (r, m, d["run"], d["evaluations"])
    v = m2_from_scratch(r, m, S, tab)
    assert abs(v - d["M2"]) < 1e-9 and abs(v - d["M2_search"]) < 1e-9, (r, m, d["run"], v, d["M2"])
    return v


def main():
    t0 = time.time()
    runs = load("runs_t4621.jsonl")
    assert len(runs) == len(CELLS) * RUNS
    by = {}
    for d in runs:
        key = (d["r"], d["m"], d["run"])
        assert (d["r"], d["m"]) in CELLS and 0 <= d["run"] < RUNS and key not in by
        by[key] = d
    # The two cells shared with T-3592 reproduce the verified T-3592 runs (sets, values, counters).
    old = {(d["r"], d["m"], d["run"]): d for d in load("runs_t3592.jsonl")}
    n_same = 0
    for r, m in T3592_CELLS:
        for i in range(RUNS):
            a, b = by[(r, m, i)], old[(r, m, i)]
            same = a["best_set"] == b["best_set"] and abs(a["M2"] - b["M2"]) < 1e-12
            same = same and all(a[c] == b[c] for c in ("evaluations", "improvements", "kicks", "restarts", "fresh_starts"))
            n_same += same
    assert n_same == len(T3592_CELLS) * RUNS, n_same
    spectra = 0
    cells = {}
    for r, m in CELLS:
        tab = [math.cos(2.0 * math.pi * j / r) + 1j * math.sin(2.0 * math.pi * j / r) for j in range(r)]
        base = sorted(m2_from_scratch(r, m, S, tab) for S in baseline_sets(r, m))
        spectra += BASELINE
        med = base[BASELINE // 2]
        lo, hi = bootstrap_median_ci(base)
        best = sorted(check_run(by[(r, m, i)], r, m, tab) for i in range(RUNS))
        spectra += RUNS
        rmed = median20(best)
        cells["r%d_m%d" % (r, m)] = {
            "log_r_over_m": round(math.log(r) / m, 4),
            "random_median_M2": round(med, 6), "random_median_ci": [round(lo, 6), round(hi, 6)],
            "search_median_M2": round(rmed, 6), "search_min_M2": round(best[0], 6), "search_max_M2": round(best[-1], 6),
            "ratio_to_random": round(rmed / med, 4),
            "parseval_floor": round((r - m) / (m * (r - 1)), 6),
        }
    diffs = {}
    for (ra, ma), (rb, mb) in PAIRS:
        a, b = cells["r%d_m%d" % (ra, ma)]["ratio_to_random"], cells["r%d_m%d" % (rb, mb)]["ratio_to_random"]
        diffs["r%d_m%d_vs_r%d_m%d" % (ra, ma, rb, mb)] = round(abs(a - b), 4)
    dv = list(diffs.values())
    if all(x <= 0.04 for x in dv):
        verdict = "supports"
    elif sum(x > 0.08 for x in dv) >= 2:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {
        "ok": True, "task": "T-4621", "no_sub_sqrt_claim": True,
        "runs": len(runs), "baseline_sets": len(CELLS) * BASELINE, "spectra_recomputed": spectra,
        "regression_runs_identical": n_same,
        "differences": diffs, "max_difference": max(dv), "differences_le_004": sum(x <= 0.04 for x in dv),
        "differences_gt_008": sum(x > 0.08 for x in dv), "verdict": verdict, "cells": cells,
    }
    # Exploratory, not part of the verdict: a second block of 20 runs per cell (run indices 20 to 39).
    try:
        rep = load("runs_rep_t4621.jsonl")
    except FileNotFoundError:
        rep = []
    if rep:
        assert len(rep) == len(CELLS) * RUNS
        seen, vals, rep_tabs = set(), {}, {}
        for d in rep:
            key = (d["r"], d["m"], d["run"])
            assert (d["r"], d["m"]) in CELLS and RUNS <= d["run"] < 2 * RUNS and key not in seen
            seen.add(key)
            if d["r"] not in rep_tabs:
                rep_tabs[d["r"]] = [math.cos(2.0 * math.pi * j / d["r"]) + 1j * math.sin(2.0 * math.pi * j / d["r"]) for j in range(d["r"])]
            vals.setdefault((d["r"], d["m"]), []).append(check_run(d, d["r"], d["m"], rep_tabs[d["r"]]))
            spectra += 1
        assert len(seen) == len(CELLS) * RUNS
        expl = {}
        for r, m in CELLS:
            name = "r%d_m%d" % (r, m)
            med = cells[name]["random_median_M2"]
            v = median20(vals[(r, m)])
            expl[name] = {"replicate_median_M2": round(v, 6), "replicate_ratio_to_random": round(v / med, 4),
                          "median_shift_between_blocks": round(abs(v - cells[name]["search_median_M2"]) / med, 4)}
        rd = {}
        for (ra, ma), (rb, mb) in PAIRS:
            a, b = expl["r%d_m%d" % (ra, ma)]["replicate_ratio_to_random"], expl["r%d_m%d" % (rb, mb)]["replicate_ratio_to_random"]
            rd["r%d_m%d_vs_r%d_m%d" % (ra, ma, rb, mb)] = round(abs(a - b), 4)
        out["exploratory_replicate"] = {"runs": len(rep), "differences": rd, "cells": expl}
        out["spectra_recomputed"] = spectra
    out["verify_s"] = round(time.time() - t0, 2)
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
