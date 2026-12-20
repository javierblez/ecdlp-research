#!/usr/bin/env python3
"""Fresh deterministic stdlib verifier for T-2328 (reads only rows_t2328.json).

Independently rescans all 3,011 cells A>=2 dividing p-1 for the 257 primes in
[201,2000], rebuilds F(p), R(p) and the least split-order ladder, checks every
shipped per-prime row, and verifies all pre-registered histograms, the 35
pure-forced primes, the 52/205 least-order split and the -493..864 gap ladder.
Prints compact JSON (<6 KB), writes results_t2328.json.  No peer code executed.
"""
import collections, json, os, statistics

HERE = os.path.dirname(os.path.abspath(__file__))
P_LO, P_HI = 201, 2000

PURE_FORCED = [227, 233, 251, 257, 283, 347, 443, 467, 499, 563, 587, 643, 947,
               971, 1019, 1049, 1097, 1163, 1187, 1193, 1217, 1283, 1307, 1427,
               1523, 1553, 1579, 1619, 1627, 1699, 1753, 1777, 1811, 1907, 1979]


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


PRIMES = [p for p in range(P_LO, P_HI + 1) if is_prime(p)]


def divisors_ge2(n):
    out = set()
    d = 1
    while d * d <= n:
        if n % d == 0:
            if d >= 2: out.add(d)
            if n // d >= 2: out.add(n // d)
        d += 1
    return sorted(out)


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2328.json"), encoding="ascii"))
    assert rows["task"] == "T-2328" and rows["n_primes"] == 257 and rows["n_cells"] == 3011
    stored = {r["p"]: r for r in rows["primes"]}
    assert len(stored) == 257

    free_hist = collections.Counter(); total_hist = collections.Counter()
    pure_hist = collections.Counter(); noprop_free_hist = collections.Counter()
    pure_forced = []; no_proper = []
    amin_forced_vals = []; amin_free_vals = []
    af_lt = []; af_gt = []; proper_gaps = []
    totalF = totalR = failures = cells = 0

    for p in PRIMES:
        F = []; R = []; nfail = 0
        for A in divisors_ge2(p - 1):
            cells += 1
            sign = 1 if A % 2 == 0 else p - 1
            R_A = sum(1 for x in range(1, p)
                      if pow(x, A, p) == 1 and pow(x + 1, A, p) == sign)
            t = 2 if A % 3 == 0 else 0
            e = R_A - t
            if e > 0:
                cond = 1 if pow(2, A, p) == sign else 0
                if cond == 1:
                    F.append(A)
                else:
                    assert e % 6 == 0
                    R.append(A)
            else:
                nfail += 1
        assert not (set(F) & set(R))
        totalF += len(F); totalR += len(R); failures += nfail
        S = sorted(F + R); assert len(S) >= 2
        free_hist[len(R)] += 1; total_hist[len(S)] += 1
        af = min(F)
        if R:
            a_free = min(R); gap = af - a_free
        else:
            a_free = None; gap = None
            pure_forced.append(p); pure_hist[len(S)] += 1
        if R and F == [p - 1]:
            no_proper.append(p); noprop_free_hist[len(R)] += 1
        if min(S) in F:
            amin_forced_vals.append(min(S))
        else:
            amin_free_vals.append(min(S))
        if R:
            if af < a_free: af_lt.append(p)
            elif af > a_free: af_gt.append(p)
            else: raise AssertionError("tie")
        if R and any(a != p - 1 for a in F):
            proper_gaps.append(af - a_free)

        exp_row = {"p": p, "F": sorted(F), "R": sorted(R), "S_count": len(S),
                   "F_count": len(F), "R_count": len(R), "A_min": S[0],
                   "A_min_forced": bool(S[0] in F), "A_f": af, "A_free": a_free,
                   "gap": gap, "pure_forced": len(R) == 0}
        assert stored[p] == exp_row, p

    assert cells == 3011 and totalF == 538 and totalR == 784 and failures == 1689
    assert totalF + totalR + failures == cells
    # A=p-1 is forced for every prime: 257 d=1-style cells; 281 proper forced.
    assert all((p - 1) in stored[p]["F"] for p in PRIMES)
    f_pm1 = sum(1 for p in PRIMES if p - 1 in stored[p]["F"])
    assert f_pm1 == 257 and totalF - f_pm1 == 281

    assert dict(sorted(free_hist.items())) == {0: 35, 1: 29, 2: 57, 3: 39, 4: 36,
        5: 22, 6: 17, 7: 10, 8: 11, 10: 1}
    assert free_hist.get(9, 0) == 0 and max(free_hist) == 10
    assert dict(sorted(total_hist.items())) == {2: 31, 3: 32, 4: 62, 5: 30, 6: 34,
        7: 21, 8: 23, 9: 16, 10: 5, 12: 2, 13: 1}
    assert min(total_hist) == 2 and max(total_hist) == 13
    assert [p for p in PRIMES if stored[p]["S_count"] == 13] == [1801]

    assert pure_forced == PURE_FORCED == rows["pure_forced_primes"]
    assert len(pure_forced) == 35
    assert dict(sorted(pure_hist.items())) == {2: 16, 3: 1, 4: 14, 5: 2, 8: 1, 10: 1}
    assert sum(s * c for s, c in pure_hist.items()) == 119
    assert len(no_proper) == 102
    assert dict(sorted(noprop_free_hist.items())) == {1: 15, 2: 23, 3: 19, 4: 13,
        5: 13, 6: 6, 7: 7, 8: 6}
    assert all(stored[p]["R_count"] > 0 for p in no_proper)

    assert len(amin_forced_vals) == 52 and len(amin_free_vals) == 205
    assert all(stored[p]["A_min"] < p - 1 for p in PRIMES if stored[p]["A_min_forced"])
    assert min(amin_forced_vals) == 11 and max(amin_forced_vals) == 989
    assert min(amin_free_vals) == 17 and max(amin_free_vals) == 911
    assert len(af_lt) == 17 and len(af_gt) == 205 and len(af_lt) + len(af_gt) == 222
    assert len(proper_gaps) == 120
    assert min(proper_gaps) == -493 and max(proper_gaps) == 864
    sg = sorted(proper_gaps)
    med_upper = sg[60]; med_low = sg[59]
    assert med_upper == 213 and med_low == 206
    assert statistics.median(proper_gaps) == 209.5
    assert sum(1 for g in proper_gaps if g < 0) == 17

    summary = {
        "ok": True, "task": "T-2328", "outcome": "supports",
        "cells": 3011, "primes": 257,
        "partition": {"F": 538, "R": 784, "failures": 1689, "sum": 3011,
                      "A_pm1_forced": 257, "proper_forced": 281,
                      "disjoint_exhaustive": True},
        "free_hist": {str(k): free_hist[k] for k in sorted(free_hist)},
        "total_hist": {str(k): total_hist[k] for k in sorted(total_hist)},
        "pure_forced": {"count": 35, "primes": pure_forced,
                        "S_hist": {str(k): pure_hist[k] for k in sorted(pure_hist)},
                        "exceptions": 119},
        "no_proper_forced": {"count": 102,
                             "free_hist": {str(k): noprop_free_hist[k] for k in sorted(noprop_free_hist)}},
        "ladder": {"A_min_forced": len(amin_forced_vals),
                   "A_min_forced_range": [min(amin_forced_vals), max(amin_forced_vals)],
                   "A_min_free": len(amin_free_vals),
                   "A_min_free_range": [min(amin_free_vals), max(amin_free_vals)],
                   "A_f_lt_A_free": len(af_lt), "A_f_gt_A_free": len(af_gt),
                   "proper_mixed": len(proper_gaps),
                   "gap_range": [min(proper_gaps), max(proper_gaps)],
                   "gap_median_upper": med_upper, "gap_median_lower": med_low,
                   "gap_median_avg": 209.5},
        "verdict": {"all_predictions_matched": True,
                    "scope": "uniform independent-unit idealisation only; data-only; no peer code executed; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    with open(os.path.join(HERE, "results_t2328.json"), "w", encoding="ascii", newline="\n") as fh:
        fh.write(out)
    print(out)


if __name__ == "__main__":
    main()
