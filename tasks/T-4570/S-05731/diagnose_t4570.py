#!/usr/bin/env python3
"""T-4570 diagnostic (exploratory, not part of the pre-registered rule).  From the run files:
  1. run-to-run spread of the free gap: the two free replicates against each other, and the
     fresh-random control (arm 3, equal in law to the free arm) against the free arm;
  2. the difference multiplicities of every final set of the free-like arms: power = sum_d c_d^2 / N
     with c_d the number of ordered pairs (a, b), a != b, a - b = d and N = m (m - 1); a Sidon set
     has power exactly 1 and no set has less;
  3. within each density class, the correlation between M^2 and the power over the 24 free-like
     final sets (arms 0, 2, 3, 4; 2 replicates; 3 cells).
Prints one JSON object."""
import collections
import json
import math

PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


def load(*names):
    return [json.loads(l) for n in names for l in open(n) if l.strip()]


def power(r, m, S):
    c = collections.Counter((a - b) % r for a in S for b in S if a != b)
    return sum(v * v for v in c.values()) / (m * (m - 1)), max(c.values())


def corr(xs, ys):
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / math.sqrt(sxx * syy)


def main():
    by = {(d["r"], d["m"], d["arm"], d["rep"]): d
          for d in load("runs.jsonl", "runs_t4467.jsonl", "runs_t4570.jsonl", "runs_t4570_static.jsonl") if d["arm"] in (0, 2, 3, 4)}
    assert len(by) == 96
    spread, fresh_over_free = [], []
    groups = collections.defaultdict(list)
    for m in PANEL:
        for r in PANEL[m]:
            gaps = {arm: [1.0 - by[(r, m, arm, rep)]["M_best"] for rep in (0, 1)] for arm in (0, 3)}
            spread.append(abs(gaps[0][0] - gaps[0][1]) / max(gaps[0]))
            fresh_over_free.append(max(gaps[3]) / max(gaps[0]))
            for rep in (0, 1):
                for arm in (0, 2, 3, 4):
                    d = by[(r, m, arm, rep)]
                    p, mx = power(r, m, d["best_set"])
                    groups[(m, r > 20000)].append((p, d["M_best"] ** 2, mx))
    classes = {}
    for (m, sparse), g in sorted(groups.items()):
        classes["m%d_%s" % (m, "sparse" if sparse else "dense")] = {
            "sets": len(g), "power_min": round(min(x[0] for x in g), 3), "power_max": round(max(x[0] for x in g), 3),
            "max_multiplicity_min": min(x[2] for x in g), "max_multiplicity_max": max(x[2] for x in g),
            "correlation_M2_power": round(corr([x[0] for x in g], [x[1] for x in g]), 2),
        }
    out = {
        "task": "T-4570", "exploratory": True,
        "free_replicate_spread_min": round(min(spread), 4), "free_replicate_spread_max": round(max(spread), 4),
        "fresh_over_free_min": round(min(fresh_over_free), 4), "fresh_over_free_max": round(max(fresh_over_free), 4),
        "classes": classes,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
