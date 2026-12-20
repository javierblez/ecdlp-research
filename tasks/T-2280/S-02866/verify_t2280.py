#!/usr/bin/env python3
"""T-2280 fresh deterministic stdlib verifier (reads only rows_t2280.json).

Recomputes all 1,204 candidate cells p in [201,2000], d in [2,20], d|(p-1),
A=(p-1)/d: R_A=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A} (equal to deg gcd of
X^A-1 and (X+1)^A-(-1)^A because A|p-1), t=2*[3|A], e=R_A-t. Checks e>=0,
1,204 cells, 184 zero-excess failures with per-d counts (zero for d=2..5,
counts 3..25 for d=6..20), the e=0 dichotomy (R_A=0 if 3 not|A; R_A=2 if
3|A), minimum e margins d=2..5 [51,24,9,6], and every failure list d=6..20
(including d=13..20). Prints compact JSON (<6 KB), writes results_t2280.json.
"""
import collections, json, os

HERE = os.path.dirname(os.path.abspath(__file__))
FAIL_COUNTS = {6: 3, 7: 3, 8: 5, 9: 4, 10: 13, 11: 5, 12: 21, 13: 5, 14: 19,
               15: 20, 16: 18, 17: 9, 18: 25, 19: 9, 20: 25}
FAIL_LISTS_13_20 = {
    13: [313, 443, 521, 1249, 1327],
    14: [211, 281, 337, 421, 463, 491, 547, 631, 659, 701, 743, 883, 911,
         1051, 1093, 1303, 1499, 1709, 1877],
    15: [211, 241, 271, 331, 421, 541, 571, 601, 631, 661, 751, 991, 1021,
         1051, 1291, 1531, 1621, 1801, 1861, 1951],
    16: [241, 337, 353, 401, 433, 449, 577, 673, 769, 881, 929, 977, 1009,
         1153, 1201, 1217, 1297, 1409],
    17: [239, 307, 409, 443, 613, 1021, 1123, 1327, 1667],
    18: [271, 307, 379, 397, 433, 487, 523, 541, 577, 739, 757, 811, 919,
         937, 991, 1009, 1063, 1153, 1171, 1279, 1459, 1621, 1747, 1783, 1999],
    19: [229, 419, 457, 571, 647, 761, 1217, 1597, 1901],
    20: [241, 281, 401, 421, 461, 541, 601, 641, 661, 701, 821, 881, 941,
         1021, 1061, 1181, 1201, 1301, 1321, 1361, 1381, 1601, 1621, 1801, 1901],
}


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def R_rootgcd(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2280.json"), encoding="ascii"))
    assert rows["task"] == "T-2280" and rows["dataonly"] is True
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257 and rows["scan"]["primes"] == primes
    cells = []; fail_by_d = {d: [] for d in range(2, 21)}
    cand = {d: 0 for d in range(2, 21)}; hits = {d: 0 for d in range(2, 21)}
    min_e = {}; max_e = {}
    for p in primes:
        for d in range(2, 21):
            if (p - 1) % d: continue
            cand[d] += 1
            A = (p - 1) // d
            R = R_rootgcd(p, A)
            t = 2 if A % 3 == 0 else 0
            e = R - t
            assert e >= 0
            exc = 1 if e > 0 else 0
            cells.append([p, d, A, R, t, e, exc])
            if exc: hits[d] += 1
            else: fail_by_d[d].append(p)
            min_e[d] = e if d not in min_e else min(min_e[d], e)
            max_e[d] = e if d not in max_e else max(max_e[d], e)
    assert len(cells) == 1204 and rows["cells"] == cells
    assert sum(len(v) for v in fail_by_d.values()) == 184
    assert rows["scan"]["failure_total"] == 184
    for d in range(2, 6):
        assert len(fail_by_d[d]) == 0 and min_e[d] == {2: 51, 3: 24, 4: 9, 5: 6}[d]
    for d in range(6, 21):
        assert len(fail_by_d[d]) == FAIL_COUNTS[d]
        assert rows["scan"]["failure_counts"][str(d)] == FAIL_COUNTS[d]
    for d in range(2, 21):
        assert rows["scan"]["candidate_counts"][str(d)] == cand[d]
        assert rows["scan"]["hit_counts"][str(d)] == hits[d]
        assert rows["failure_lists_by_d"][str(d)] == sorted(fail_by_d[d])
    # Dichotomy on all zero-excess cells (both as scanned and as shipped).
    for p, d, A, R, t, e, exc in cells:
        assert (t == 2) == (A % 3 == 0)
        if e == 0:
            assert (R == 0) if t == 0 else (R == 2)
            assert exc == 0
    for d in range(13, 21):
        assert sorted(fail_by_d[d]) == FAIL_LISTS_13_20[d]
    assert rows["dichotomy"]["all_zero_excess_cells_checked"] is True
    assert min(min_e.values()) == 0 and rows["scan"]["min_e_all"] == 0
    assert rows["scan"]["max_e_all"] == max(max_e.values())

    summary = {
        "ok": True, "task": "T-2280",
        "scan": {"primes": 257, "cells": 1204, "cells_matched": 1204,
                 "candidate_counts": {str(d): cand[d] for d in range(2, 21)},
                 "hit_counts": {str(d): hits[d] for d in range(2, 21)},
                 "failure_counts_d2_d20": {str(d): len(fail_by_d[d]) for d in range(2, 21)},
                 "failure_total": 184, "e_nonnegative_all": True,
                 "min_e_d2_d5": {str(d): min_e[d] for d in range(2, 6)},
                 "min_e_all": min(min_e.values()), "max_e_all": max(max_e.values())},
        "dichotomy": {"all_184_zero_excess_cells_checked": True,
                      "e0_and_3_not_div_A_R0": True, "e0_and_3_div_A_R2": True,
                      "other_zero_excess_root_counts": 0,
                      "proof_note": "when 3|A the two primitive cube roots give two universal close3 pairs so R_A>=2; when 3 not|A t=0 and R_A>=0; hence e>=0"},
        "failure_lists_by_d": {str(d): sorted(fail_by_d[d]) for d in range(6, 21)},
        "d13_d20_lists_match": True,
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 1,204 candidate cells freshly scanned: e>=0 everywhere; 184 failures exactly with per-d counts d2..5=0 and d6..20=3,3,5,4,13,5,21,5,19,20,18,9,25,9,25; every e=0 cell has R_A=0 when 3 not|A and R_A=2 when 3|A; d=13..20 failure lists match; min e margins d2..5=51,24,9,6.",
                    "scope": "uniform independent-unit fold idealisation only; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2280.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
