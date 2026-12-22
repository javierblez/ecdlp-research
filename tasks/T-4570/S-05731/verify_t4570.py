#!/usr/bin/env python3
"""T-4570 verifier (pure stdlib): tightness or additive structure behind the Sidon arm's advantage?

Inputs (same directory):
  runs.jsonl               the verified T-3981 runs: arm 0 (free) and arm 1 (Sidon), 2 replicates
  runs_t4467.jsonl         the verified T-4467 runs: arm 2 (distance-filtered free search)
  sidon_timelines.jsonl    the Sidon arm rerun with timeline recording: the Sidon-valid fraction of
                           its set (exact neighbourhood size over m r) every 100 rounds, "nb_timeline"
  runs_t4570.jsonl         arm 3, fresh-random control: a proposal passes when a fresh uniform variate
                           is below f.  The accepted proposals are independent uniform pairs, the
                           proposal distribution of the free arm.
  runs_t4570_static.jsonl  arm 4, the rate-matched arm of the task: a pair (a, x) is admissible when
                           the fixed SplitMix64 hash of the pair is below f times 2^64; the admissible
                           pairs are listed when the set or f changes and 48 of them are sampled with
                           replacement per round, as the Sidon arm samples its neighbourhood.
  In both arms f is the timeline value of the Sidon arm of the same cell and replicate at the same
  round.  ruler.json holds the Bose-Chowla marks printed by the program.

The verifier rebuilds the ruler, checks every starter, certifies the 24 Sidon sets, checks that
the Sidon reruns equal the T-3981 runs and that each timeline starts at the neighbourhood size
T-3981 recorded, checks that both rate arms used the timeline values (recorded mean f; draw count
against the rate for arm 3), recomputes all 120 best spectra by exact DFT and applies the rule to
arm 4:
  supports if in at least 10 of 12 cells gap(rate)/gap(free) is in [0.99, 1.01] and
           gap(rate)/gap(Sidon) < 0.99;
  refutes if the median of gap(rate)/gap(Sidon) is >= 0.995 or the rate arm beats the Sidon arm in
           at least 4 cells; otherwise inconclusive.
Gaps are best of the 2 replicates per arm and cell.  Arm 3 is reported as a control.
"""
import json
import math
import time

PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}
ARMS = (0, 1, 2, 3, 4)
REPS = (0, 1)


def bose_chowla64():
    exp, log = [0] * 126, [0] * 64
    x = 1
    for i in range(63):
        exp[i] = x
        log[x] = i
        x <<= 1
        if x & 64:
            x ^= 0x43
    for i in range(63, 126):
        exp[i] = exp[i - 63]

    def mul(a, b):
        return exp[log[a] + log[b]] if a and b else 0

    def sqr(a):
        return exp[(2 * log[a]) % 63] if a else 0

    def trace(v):
        t, s = v, v
        for _ in range(5):
            s = sqr(s)
            t ^= s
        return t

    c = next(v for v in range(1, 64) if trace(v) == 1)

    def g2mul(a, b):
        hh = mul(a[0], b[0])
        return (hh ^ mul(a[0], b[1]) ^ mul(a[1], b[0]), mul(a[1], b[1]) ^ mul(c, hh))

    def g2pow(a, e):
        r = (0, 1)
        while e:
            if e & 1:
                r = g2mul(r, a)
            a = g2mul(a, a)
            e >>= 1
        return r

    theta = next((1, l) for l in range(1, 64) if all(g2pow((1, l), 4095 // p) != (0, 1) for p in (3, 5, 7, 13)))
    alpha = g2pow(theta, 63)
    marks, y = [], (0, 1)
    for a in range(4095):
        if y[0] == alpha[0]:
            marks.append(a)
        y = g2mul(y, theta)
    return marks, c


def is_sidon(r, S):
    seen = set()
    for a in S:
        for b in S:
            if a != b:
                x = (a - b) % r
                if x in seen:
                    return False
                seen.add(x)
    return True


def load(name):
    return [json.loads(l) for l in open(name) if l.strip()]


def median12(vals):
    s = sorted(vals)
    return 0.5 * (s[5] + s[6])


def main():
    t0 = time.perf_counter()
    marks, c = bose_chowla64()
    ruler = json.load(open("ruler.json"))
    assert ruler["list"] == marks and len(marks) == 64 and ruler["c"] == c
    sub48 = [x for i, x in enumerate(sorted(marks)) if i % 4 != 3]
    runs = load("runs.jsonl") + load("runs_t4467.jsonl") + load("runs_t4570.jsonl") + load("runs_t4570_static.jsonl")
    assert len(runs) == 120
    by, tabs, n_dft = {}, {}, 0
    for d in runs:
        r, m, arm, rep = d["r"], d["m"], d["arm"], d["rep"]
        assert r in PANEL[m] and arm in ARMS and rep in REPS and (r, m, arm, rep) not in by
        assert d["rounds"] == 3000 and d["P"] == 48 and d["F"] == 4
        assert len(d["best_set"]) == m and len(set(d["best_set"])) == m and all(0 <= x < r for x in d["best_set"])
        assert sorted(d["starter"]) == sorted(x % r for x in (marks if m == 64 else sub48))
        if arm == 1:
            assert is_sidon(r, d["best_set"]) and d["sidon"] == 1
        if arm == 2:
            assert abs(d["filter_threshold"] - r / (4.0 * m)) < 5e-4 and d["short_rounds"] == 0   # printed to 3 decimals
        if r not in tabs:
            tabs[r] = [complex(math.cos(2.0 * math.pi * j / r), math.sin(2.0 * math.pi * j / r)) for j in range(r)]
        tab = tabs[r]

        def m_of(S):
            nonlocal n_dft
            n_dft += 1
            best = 0.0
            for k in range(1, (r - 1) // 2 + 1):
                acc = 0j
                for a in S:
                    acc += tab[(k * a) % r]
                v = acc.real * acc.real + acc.imag * acc.imag
                if v > best:
                    best = v
            return math.sqrt(best) / m

        mb = m_of(d["best_set"])
        assert abs(mb - d["M_best"]) < 2e-9 and abs(mb - d["M_recomputed"]) < 2e-9, (r, m, arm, rep, mb, d["M_best"])
        by[(r, m, arm, rep)] = {"M": mb, "gap": 1.0 - mb, "run": d}
    # The Sidon reruns reproduce the T-3981 runs; each timeline is 30 samples every 100 rounds and
    # starts at the neighbourhood size T-3981 recorded for the same run.
    timelines, t3981_fraction = {}, {}
    sidon2 = load("sidon_timelines.jsonl")
    assert len(sidon2) == 24
    for d in sidon2:
        r, m, rep = d["r"], d["m"], d["rep"]
        assert d["arm"] == 1 and (r, m, rep) not in timelines
        ref = by[(r, m, 1, rep)]["run"]
        assert d["best_set"] == ref["best_set"] and abs(d["M_best"] - ref["M_best"]) < 1e-12
        assert all(d[k] == ref[k] for k in ("improvements", "kicks", "restarts", "neighbourhood_start", "neighbourhood_mean"))
        tl = d["nb_timeline"]
        assert len(tl) == 30 and all(v > 0 for v in tl)
        assert abs(tl[0] * m * r - ref["neighbourhood_start"]) < 0.01, (r, m, rep, tl[0] * m * r, ref["neighbourhood_start"])
        timelines[(r, m, rep)] = tl
        t3981_fraction[(r, m, rep)] = ref["neighbourhood_mean"] / (m * r)
    cells, draw_ratios = {}, []
    for m in PANEL:
        for r in PANEL[m]:
            for rep in REPS:
                tl = timelines[(r, m, rep)]
                used = sum(tl[min(i // 100, 29)] for i in range(3000)) / 3000      # the timeline mean
                d = by[(r, m, 3, rep)]["run"]
                # Arm 3 used the timeline of its own replicate: rate updated once per 100 rounds, the recorded
                # mean f is the timeline mean, and the draw count matches the rate (48 accepted proposals per
                # round cost 48 / f draws on average).
                assert d["rate_updates"] == 30 and d["short_rounds"] == 0 and abs(d["rate_f_mean"] - used) < 1e-8, (r, m, rep)
                predicted = 48.0 * sum(1.0 / tl[min(i // 100, 29)] for i in range(3000)) / 3000
                draw_ratios.append(d["mean_draws_per_round"] / predicted)
                d4 = by[(r, m, 4, rep)]["run"]
                # Arm 4 used the same table: 30 rate updates and at least one rebuild of the admissible list each.
                assert d4["rate_updates"] == 30 and abs(d4["rate_f_mean"] - used) < 1e-8 and d4["rate4_builds"] >= 30, (r, m, rep)
                assert d4["rate4_min"] >= 0 and d4["rate4_max"] <= m * r
            best = {arm: max(by[(r, m, arm, rep)]["gap"] for rep in REPS) for arm in ARMS}
            fixed_over_free, fixed_over_sidon = best[4] / best[0], best[4] / best[1]
            cells["m%d_r%d" % (m, r)] = {
                "density": round(m * (m - 1) / (r - 1), 4),
                "gap_free": round(best[0], 6), "gap_sidon": round(best[1], 6), "gap_filtered": round(best[2], 6),
                "gap_fresh": round(best[3], 6), "gap_fixed": round(best[4], 6),
                "fixed_over_free": round(fixed_over_free, 4), "fixed_over_sidon": round(fixed_over_sidon, 4),
                "fresh_over_free": round(best[3] / best[0], 4), "fresh_over_sidon": round(best[3] / best[1], 4),
                "filtered_over_free": round(best[2] / best[0], 4), "filtered_over_sidon": round(best[2] / best[1], 4),
                "free_over_sidon": round(best[0] / best[1], 4),
                "in_band_free": 0.99 <= fixed_over_free <= 1.01, "below_099_sidon": fixed_over_sidon < 0.99,
                "fixed_beats_sidon": best[4] > best[1], "fixed_below_free": best[4] < best[0],
                "sidon_neighbourhood_first_last": [round(timelines[(r, m, 0)][0] * m * r, 2), round(timelines[(r, m, 0)][-1] * m * r, 2)],
                "fixed_admissible_mean": round(by[(r, m, 4, 0)]["run"]["rate4_mean"], 1),
                "fixed_frozen_rounds": [by[(r, m, 4, rep)]["run"]["frozen_rounds"] for rep in REPS],
                "fixed_improvements": [by[(r, m, 4, rep)]["run"]["improvements"] for rep in REPS],
                "fresh_mean_draws_per_round": round(by[(r, m, 3, 0)]["run"]["mean_draws_per_round"], 1),
            }
    vals = list(cells.values())
    both = sum(v["in_band_free"] and v["below_099_sidon"] for v in vals)
    rs = sorted(v["fixed_over_sidon"] for v in vals)
    rf = sorted(v["fixed_over_free"] for v in vals)
    n_beats = sum(v["fixed_beats_sidon"] for v in vals)
    assert min(draw_ratios) > 0.5 and max(draw_ratios) < 2.0, draw_ratios      # arm 3 drew at the stated rate
    if both >= 10:
        verdict = "supports"
    elif median12(rs) >= 0.995 or n_beats >= 4:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {
        "ok": True, "task": "T-4570", "no_sub_sqrt_claim": True,
        "runs": 120, "sidon_reruns_identical": 24, "dft_recomputed": n_dft, "sidon_sets_certified": 24,
        "cells_with_both_conditions": both, "cells_in_band_free": sum(v["in_band_free"] for v in vals),
        "cells_below_099_sidon": sum(v["below_099_sidon"] for v in vals), "cells_fixed_beats_sidon": n_beats,
        "cells_fixed_below_free": sum(v["fixed_below_free"] for v in vals),
        "fixed_over_free_median": round(median12(rf), 4), "fixed_over_free_min": round(rf[0], 4), "fixed_over_free_max": round(rf[-1], 4),
        "fixed_over_sidon_median": round(median12(rs), 4), "fixed_over_sidon_min": round(rs[0], 4), "fixed_over_sidon_max": round(rs[-1], 4),
        "fresh_over_free_median": round(median12([v["fresh_over_free"] for v in vals]), 4),
        "fresh_over_free_min": round(min(v["fresh_over_free"] for v in vals), 4), "fresh_over_free_max": round(max(v["fresh_over_free"] for v in vals), 4),
        "fresh_over_sidon_median": round(median12([v["fresh_over_sidon"] for v in vals]), 4),
        "draws_over_predicted_min": round(min(draw_ratios), 4), "draws_over_predicted_max": round(max(draw_ratios), 4),
        "verdict": verdict, "cells": cells, "verify_s": round(time.perf_counter() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
