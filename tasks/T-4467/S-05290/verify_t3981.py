#!/usr/bin/env python3
"""T-3981 verifier (pure stdlib): recompute every reported spectrum, certify Sidon, decide.

Inputs in the working directory: runs.jsonl (one line per search run: cell, arm, replicate,
starter, best set, counters) and ruler.json (the Bose-Chowla marks printed by the program).
The verifier
  1. rebuilds the Bose-Chowla ruler with q = 64 in GF(64^2) on its own and checks the starter,
  2. certifies the Sidon property of every best set of the Sidon arm,
  3. recomputes M(S) by exact DFT for every starter and best set,
  4. forms the per-cell cost = gap(Sidon, best of 2) / gap(free, best of 2), and M^2/P, M^2/Q,
  5. applies the pre-registered rule.
"""
import json
import math
import time

PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


def bose_chowla64():
    """Bose-Chowla set with q = 64 in GF(64) = GF(2)[z]/(z^6+z+1) and GF(4096) = GF(64)[u]/(u^2+u+c)."""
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

    def trace(v):                      # absolute trace of v from GF(64) to GF(2)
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
        if y[0] == alpha[0]:            # theta^a + alpha lies in GF(64)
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
    assert is_sidon(4095, marks)
    sub48 = [x for i, x in enumerate(sorted(marks)) if i % 4 != 3]
    runs = [json.loads(l) for l in open("runs.jsonl") if l.strip()]
    assert len(runs) == 48
    tabs, by, n_dft = {}, {}, 0
    for d in runs:
        r, m, arm, rep = d["r"], d["m"], d["arm"], d["rep"]
        assert r in PANEL[m] and arm in (0, 1) and rep in (0, 1) and (r, m, arm, rep) not in by
        assert len(d["best_set"]) == m and len(set(d["best_set"])) == m and all(0 <= x < r for x in d["best_set"])
        assert sorted(d["starter"]) == sorted(x % r for x in (marks if m == 64 else sub48))
        if arm == 1:
            assert is_sidon(r, d["best_set"]) and d["sidon"] == 1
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
        ms = m_of(d["starter"])
        assert abs(mb - d["M_best"]) < 2e-9 and abs(mb - d["M_recomputed"]) < 2e-9, (r, m, arm, rep, mb, d["M_best"])
        assert abs(ms - d["M_start"]) < 2e-9
        by[(r, m, arm, rep)] = {"M": mb, "gap": 1.0 - mb, "M_start": ms, "run": d}
    cells = {}
    for m in PANEL:
        for r in PANEL[m]:
            P = (r - m) / (m * (r - 1))
            Q = math.sqrt((r * (2 * m * m - m) / m ** 4 - 1) / (r - 1))
            best = {arm: max(by[(r, m, arm, rep)]["gap"] for rep in (0, 1)) for arm in (0, 1)}
            cells["m%d_r%d" % (m, r)] = {
                "density": round(m * (m - 1) / (r - 1), 4),
                "gap_sidon": round(best[1], 6), "gap_free": round(best[0], 6), "cost": round(best[1] / best[0], 4),
                "M2_sidon_over_P": round((1 - best[1]) ** 2 / P, 4), "M2_sidon_over_Q": round((1 - best[1]) ** 2 / Q, 4),
                "M2_free_over_P": round((1 - best[0]) ** 2 / P, 4), "M2_free_over_Q": round((1 - best[0]) ** 2 / Q, 4),
                "gap_sidon_reps": [round(by[(r, m, 1, rep)]["gap"], 6) for rep in (0, 1)],
                "gap_free_reps": [round(by[(r, m, 0, rep)]["gap"], 6) for rep in (0, 1)],
                "gap_starter": round(1 - by[(r, m, 0, 0)]["M_start"], 6),
                "neighbourhood_mean_sidon": round(by[(r, m, 1, 0)]["run"]["neighbourhood_mean"], 1),
            }
    costs = sorted(v["cost"] for v in cells.values())
    median = 0.5 * (costs[5] + costs[6])
    if median >= 0.97 and costs[0] >= 0.93:
        verdict = "supports"
    elif median <= 0.93 or costs[0] < 0.85:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    # Forced-repair test: every kick repairs instead of using a valid swap.
    fr = [json.loads(l) for l in open("force_repair_test.txt") if l.strip()]
    assert len(fr) == 6 and all(x["arm"] == 1 and x["sidon"] == 1 and x["rounds"] == 600 for x in fr)
    fr_ratio = []
    for x in fr:
        assert is_sidon(x["r"], x["best_set"])
        fr_ratio.append((1 - x["M_best"]) / cells["m%d_r%d" % (x["m"], x["r"])]["gap_sidon"])
    force_repair = {"repairs_ok": sum(x["repairs_ok"] for x in fr), "repairs_fail": sum(x["repairs_fail"] for x in fr),
                    "gap_ratio_to_main_min": round(min(fr_ratio), 4), "gap_ratio_to_main_max": round(max(fr_ratio), 4)}
    out = {
        "ok": True, "task": "T-3981", "no_sub_sqrt_claim": True, "force_repair": force_repair,
        "ruler_marks": len(marks), "ruler_constant": c, "runs": len(runs), "dft_recomputed": n_dft,
        "sidon_sets_certified": sum(1 for d in runs if d["arm"] == 1),
        "rounds": runs[0]["rounds"], "cost_median": round(median, 4), "cost_min": round(costs[0], 4),
        "cost_max": round(costs[-1], 4), "cells_cost_ge_095": sum(v["cost"] >= 0.95 for v in cells.values()),
        "sidon_frozen_rounds_total": sum(d["frozen_rounds"] for d in runs if d["arm"] == 1),
        "sidon_repairs": [sum(d["repairs_ok"] for d in runs if d["arm"] == 1), sum(d["repairs_fail"] for d in runs if d["arm"] == 1)],
        "verdict": verdict, "cells": cells, "verify_s": round(time.perf_counter() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
