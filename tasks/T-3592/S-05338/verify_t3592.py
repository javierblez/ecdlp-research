#!/usr/bin/env python3
"""T-3592 verifier (pure stdlib): sparse flat step sets versus the uniform random median.

Input: runs.jsonl (one line per search run: cell, run index, best set, M^2 as reported by the
search, counters).  The verifier
  1. regenerates the 300 uniform random baseline sets of every cell from the published seed rule
     and computes their M^2 from scratch (median, 95 percent bootstrap interval),
  2. checks every reported run: the set is an m-subset of Z/rZ, the evaluation budget is 20000,
     and M^2 recomputed from scratch agrees with the reported value,
  3. applies the rule: supports if in every cell the median over the 20 runs of the best M^2 is
     at most 0.80 times the random median; refutes if it is at least 0.95 times in every cell;
     otherwise inconclusive.  The hypothesis's two conditions (at least 10 of 20 runs at least
     20 percent below the median, and above the Parseval floor) are reported as well.
  4. If runs_supp.jsonl is present (exploratory runs of the m = 8 cells at 60000 evaluations),
     recomputes those too and reports them apart from the verdict.
"""
import json
import math
import random
import time

RS = (4093, 8209, 16363)
MS = (8, 16)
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
    """The 300 uniform random sets of a cell, from the published seed rule."""
    return [random.Random((r * 1000003 + m) * 7919 + 1000003 + i).sample(range(r), m) for i in range(BASELINE)]


def bootstrap_median_ci(vals, reps=2000, seed=7):
    rng = random.Random(seed)
    meds = sorted(sorted(rng.choices(vals, k=len(vals)))[len(vals) // 2] for _ in range(reps))
    return meds[int(0.025 * reps)], meds[int(0.975 * reps)]


def main():
    t0 = time.time()
    runs = [json.loads(l) for l in open("runs.jsonl") if l.strip()]
    assert len(runs) == len(RS) * len(MS) * RUNS
    by = {}
    for d in runs:
        key = (d["r"], d["m"], d["run"])
        assert d["r"] in RS and d["m"] in MS and 0 <= d["run"] < RUNS and key not in by
        by[key] = d
    cells = {}
    for r in RS:
        half = (r - 1) // 2
        tab = [math.cos(2.0 * math.pi * j / r) + 1j * math.sin(2.0 * math.pi * j / r) for j in range(r)]
        for m in MS:
            base = sorted(m2_from_scratch(r, m, S, tab) for S in baseline_sets(r, m))
            med = base[BASELINE // 2]
            lo, hi = bootstrap_median_ci(base)
            best = []
            for run in range(RUNS):
                d = by[(r, m, run)]
                S = d["best_set"]
                assert len(S) == m and len(set(S)) == m and all(0 <= x < r for x in S)
                assert d["evaluations"] == BUDGET
                v = m2_from_scratch(r, m, S, tab)
                assert abs(v - d["M2"]) < 1e-9 and abs(v - d["M2_search"]) < 1e-9, (r, m, run, v, d["M2"])
                best.append(v)
            best.sort()
            rmed = best[RUNS // 2 - 1: RUNS // 2 + 1]
            rmed = 0.5 * (rmed[0] + rmed[1])
            floor = (r - m) / (m * (r - 1))
            cells["r%d_m%d" % (r, m)] = {
                "random_median_M2": round(med, 6), "random_median_ci": [round(lo, 6), round(hi, 6)],
                "search_median_M2": round(rmed, 6), "search_min_M2": round(best[0], 6), "search_max_M2": round(best[-1], 6),
                "ratio_to_random": round(rmed / med, 4), "parseval_floor": round(floor, 6),
                "runs_20pct_below_random": sum(v <= 0.8 * med for v in best),
                "all_above_floor": best[0] > floor,
                "log_r_over_m": round(math.log(r) / m, 4), "random_median_over_log_r_over_m": round(med / (math.log(r) / m), 4),
            }
    # Exploratory, not part of the verdict: the m = 8 cells at three times the budget, if present.
    expl = None
    try:
        supp = [json.loads(l) for l in open("runs_supp.jsonl") if l.strip()]
    except FileNotFoundError:
        supp = []
    if supp:
        expl = {}
        tabs = {r: [math.cos(2.0 * math.pi * j / r) + 1j * math.sin(2.0 * math.pi * j / r) for j in range(r)] for r in RS}
        meds = {r: cells["r%d_m8" % r]["random_median_M2"] for r in RS}
        for r in RS:
            vals = []
            for d in supp:
                if d["r"] != r or d["m"] != 8:
                    continue
                assert d["evaluations"] == 60000 and len(set(d["best_set"])) == 8
                v = m2_from_scratch(r, 8, d["best_set"], tabs[r])
                assert abs(v - d["M2"]) < 1e-9
                vals.append(v)
            vals.sort()
            expl["r%d_m8" % r] = {"runs": len(vals), "median_M2": round(0.5 * (vals[(len(vals) - 1) // 2] + vals[len(vals) // 2]), 6),
                                  "min_M2": round(vals[0], 6), "ratio_to_random": round(0.5 * (vals[(len(vals) - 1) // 2] + vals[len(vals) // 2]) / meds[r], 4)}
    ratios = [v["ratio_to_random"] for v in cells.values()]
    if all(x <= 0.80 for x in ratios):
        verdict = "supports"
    elif all(x >= 0.95 for x in ratios):
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    hyp = all(v["runs_20pct_below_random"] >= 10 and v["all_above_floor"] for v in cells.values())
    out = {
        "ok": True, "task": "T-3592", "no_sub_sqrt_claim": True,
        "runs": len(runs), "baseline_sets": len(cells) * BASELINE, "spectra_recomputed": len(runs) + len(cells) * BASELINE,
        "ratio_max": max(ratios), "ratio_min": min(ratios),
        "cells_ratio_le_080": sum(x <= 0.80 for x in ratios), "cells_ratio_ge_095": sum(x >= 0.95 for x in ratios),
        "hypothesis_conditions_hold": hyp, "verdict": verdict,
        "exploratory_m8_3x_budget": expl,
        "cells": cells, "verify_s": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
