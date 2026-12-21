#!/usr/bin/env python3
"""T-3298 synthesis verifier (pure stdlib).

Input: the per-cell statistics of the verified T-3298 partials S-04018 and S-04091
(mean adds/sqrt(r), escapes per million adds, cap restarts, total group additions).
The two clean-room engines agree to four decimals on the seeded MINL grid, so the
pre-registered verdict is a deterministic function of these numbers. This script
re-applies the rule unchanged and adds two exact computations:

  A. The cap restarts are traps, not chance tail events: under geometric trails with
     mean 2^DB and trail cap c * 2^DB, the expected number of capped trails and the
     Poisson probability of the observed counts.
  B. The escape-hazard bands are absolute; relative to L=16 the L=4 and L=1 hazards
     differ by a few tenths of a percent and a few percent respectively.
"""
import json
import math
import time

DB = 12
R_BITS = 44
CELLS = ["g2_j16", "g2_j32", "g2_j64", "g4_j8", "g4_j16", "g4_j32", "g6_j8", "g6_j16", "g6_j32"]
GJ = {"g2_j16": 32, "g2_j32": 64, "g2_j64": 128, "g4_j8": 32, "g4_j16": 64, "g4_j32": 128,
      "g6_j8": 48, "g6_j16": 96, "g6_j32": 192}
# S-04091 per-cell table: mean adds/sqrt(r), escapes per million adds, cap restarts.
L1 = {"g2_j16": (1.0340, 32660.1, 2), "g2_j32": (1.0374, 15903.1, 0), "g2_j64": (0.8856, 7877.1, 0),
      "g4_j8": (0.7704, 32693.2, 0), "g4_j16": (0.7552, 15896.2, 0), "g4_j32": (0.7353, 7875.9, 0),
      "g6_j8": (0.6463, 22742.6, 0), "g6_j16": (0.5762, 10765.9, 0), "g6_j32": (0.5344, 5291.9, 0)}
L4 = {"g2_j16": (1.0164, 31575.6, 1), "g2_j32": (1.0111, 15648.4, 0), "g2_j64": (0.9384, 7806.0, 0),
      "g4_j8": (0.8453, 31533.1, 0), "g4_j16": (0.7628, 15647.0, 0), "g4_j32": (0.7781, 7815.1, 0),
      "g6_j8": (0.5611, 21895.7, 0), "g6_j16": (0.5875, 10641.1, 0), "g6_j32": (0.5627, 5258.6, 0)}
L16 = {"g2_j16": (0.9819, 31452.1, 0), "g2_j32": (1.0005, 15630.3, 0), "g2_j64": (0.8993, 7804.5, 0),
       "g4_j8": (0.8238, 31396.9, 0), "g4_j16": (0.7629, 15634.4, 0), "g4_j32": (0.7703, 7810.5, 0),
       "g6_j8": (0.5702, 21820.1, 0), "g6_j16": (0.5934, 10633.3, 0), "g6_j32": (0.5660, 5258.4, 0)}
SOLVES = 160            # 20 curves x 8 targets per cell and lookback
ADDS_TOTAL = 11603946826  # S-04091


def hazard(epm, gj):
    return epm / (1e6 / gj)


def poisson_tail(mean, k):
    """P(X >= k) for Poisson(mean): the series from the term k upward."""
    if mean <= 0.0:
        return 0.0
    term = math.exp(-mean) * mean ** k / math.factorial(k)
    total, i = term, k
    while term > 1e-18 * total and i < k + 200:
        i += 1
        term *= mean / i
        total += term
    return total


def main():
    t0 = time.perf_counter()
    haz = {L: {c: hazard(tab[c][1], GJ[c]) for c in CELLS} for L, tab in (("1", L1), ("4", L4), ("16", L16))}
    caps = {"1": sum(v[2] for v in L1.values()), "4": sum(v[2] for v in L4.values()), "16": sum(v[2] for v in L16.values())}
    ratio = {c: L1[c][0] / L16[c][0] for c in CELLS}
    c1 = caps["1"] == 0
    c2 = all(0.95 <= haz["1"][c] <= 1.12 for c in CELLS)
    c3a = all(0.85 <= ratio[c] <= 1.15 for c in CELLS)
    c3b = all(0.97 <= haz["4"][c] <= 1.05 for c in CELLS)
    refute = caps["1"] > 5 or sum(ratio[c] > 1.30 for c in CELLS) >= 2
    pre = "supports" if (c1 and c2 and c3a and c3b) else ("refutes" if refute else "inconclusive")

    # A. Trails are geometric with mean 2^DB under the distinguished-point model.
    mean_len = 2 ** DB
    n_trails = ADDS_TOTAL / mean_len
    per_cell_adds_g2j16_l1 = L1["g2_j16"][0] * 2 ** (R_BITS / 2) * SOLVES
    n_cell = per_cell_adds_g2j16_l1 / mean_len
    trap = {}
    for cap_mult in (20, 40):
        p_cap = (1.0 - 1.0 / mean_len) ** (cap_mult * mean_len)
        trap[f"cap_{cap_mult}"] = {
            "p_capped_trail": p_cap,
            "expected_caps_all": n_trails * p_cap,
            "p_ge_3_all": poisson_tail(n_trails * p_cap, 3),
            "p_ge_2_g2j16_l1": poisson_tail(n_cell * p_cap, 2),
        }
    # B. Escape hazards relative to L=16.
    rel4 = {c: haz["4"][c] / haz["16"][c] for c in CELLS}
    rel1 = {c: haz["1"][c] / haz["16"][c] for c in CELLS}
    out = {
        "ok": True, "task": "T-3298", "no_speedup_claim": True,
        "pre_registered_verdict": pre,
        "checks": {"l1_zero_caps": c1, "l1_esc_95_112": c2, "l1_over_l16_85_115": c3a, "l4_esc_97_105": c3b},
        "caps": caps, "l1_cells_with_caps": [c for c in CELLS if L1[c][2]], "l4_cells_with_caps": [c for c in CELLS if L4[c][2]],
        "l4_esc_max": round(max(haz["4"].values()), 4), "l16_esc_g6_j8": round(haz["16"]["g6_j8"], 4),
        "l4_over_l16_esc_max_dev": round(max(abs(v - 1.0) for v in rel4.values()), 4),
        "l1_over_l16_esc_max_dev": round(max(abs(v - 1.0) for v in rel1.values()), 4),
        "l1_over_l16_adds_range": [round(min(ratio.values()), 4), round(max(ratio.values()), 4)],
        "trap_bound": {k: {kk: (round(vv, 6) if vv >= 1e-6 else float("%.3e" % vv)) for kk, vv in v.items()} for k, v in trap.items()},
        "trails_est": int(n_trails),
        "verify_s": round(time.perf_counter() - t0, 4),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
