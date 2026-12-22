#!/usr/bin/env python3
"""T-4467 verifier (pure stdlib): is the Sidon arm's advantage explained by far proposals?

Inputs: runs.jsonl (the verified T-3981 runs: arm 0 = free, arm 1 = Sidon, 2 replicates per
cell) and runs_t4467.jsonl (arm 2 = distance-filtered free search, same start, seeds, rounds,
proposals and evaluations), ruler.json (the Bose-Chowla marks printed by the program).
The verifier rebuilds the Bose-Chowla ruler with q = 64 in GF(64^2), checks every starter,
certifies every Sidon set, recomputes all 72 spectra by exact DFT, and forms per cell the three
gaps (best of 2 replicates per arm) and the ratio gap(filtered) / gap(Sidon).
Rule: supports if every cell has ratio in [0.99, 1.01] and gap(filtered) >= gap(free);
refutes if the median ratio is <= 0.98 or at least 4 cells are below 0.98; else inconclusive.
"""
import json
import math
import time

PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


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


def main():
    t0 = time.perf_counter()
    marks, c = bose_chowla64()
    ruler = json.load(open("ruler.json"))
    assert ruler["list"] == marks and len(marks) == 64 and ruler["c"] == c
    sub48 = [x for i, x in enumerate(sorted(marks)) if i % 4 != 3]
    runs = [json.loads(l) for l in open("runs.jsonl") if l.strip()] + [json.loads(l) for l in open("runs_t4467.jsonl") if l.strip()]
    assert len(runs) == 72
    by, tabs, n_dft = {}, {}, 0
    for d in runs:
        r, m, arm, rep = d["r"], d["m"], d["arm"], d["rep"]
        assert r in PANEL[m] and arm in (0, 1, 2) and rep in (0, 1) and (r, m, arm, rep) not in by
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
    cells = {}
    for m in PANEL:
        for r in PANEL[m]:
            best = {arm: max(by[(r, m, arm, rep)]["gap"] for rep in (0, 1)) for arm in (0, 1, 2)}
            ratio = best[2] / best[1]
            cells["m%d_r%d" % (m, r)] = {
                "density": round(m * (m - 1) / (r - 1), 4),
                "gap_free": round(best[0], 6), "gap_sidon": round(best[1], 6), "gap_filtered": round(best[2], 6),
                "filtered_over_sidon": round(ratio, 4), "filtered_over_free": round(best[2] / best[0], 4),
                "filtered_at_least_free": best[2] >= best[0],
                "gap_filtered_reps": [round(by[(r, m, 2, rep)]["gap"], 6) for rep in (0, 1)],
                "mean_draws_per_round": round(by[(r, m, 2, 0)]["run"]["mean_draws_per_round"], 1),
                "filter_acceptance": round(48.0 / by[(r, m, 2, 0)]["run"]["mean_draws_per_round"], 4),
            }
    ratios = sorted(v["filtered_over_sidon"] for v in cells.values())
    median = 0.5 * (ratios[5] + ratios[6])
    n_in_band = sum(0.99 <= v["filtered_over_sidon"] <= 1.01 for v in cells.values())
    n_below_098 = sum(v["filtered_over_sidon"] < 0.98 for v in cells.values())
    n_ge_free = sum(v["filtered_at_least_free"] for v in cells.values())
    if n_in_band == 12 and n_ge_free == 12:
        verdict = "supports"
    elif median <= 0.98 or n_below_098 >= 4:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    fo = sorted(v["filtered_over_free"] for v in cells.values())
    out = {
        "ok": True, "task": "T-4467", "no_sub_sqrt_claim": True,
        "ruler_marks": len(marks), "runs": 72, "dft_recomputed": n_dft, "sidon_sets_certified": 24,
        "ratio_median": round(median, 4), "ratio_min": round(ratios[0], 4), "ratio_max": round(ratios[-1], 4),
        "cells_in_band": n_in_band, "cells_below_098": n_below_098, "cells_filtered_at_least_free": n_ge_free,
        "filtered_over_free_median": round(0.5 * (fo[5] + fo[6]), 4),
        "filter_acceptance_min": round(min(v["filter_acceptance"] for v in cells.values()), 4),
        "verdict": verdict, "cells": cells, "verify_s": round(time.perf_counter() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
