#!/usr/bin/env python3
"""T-2271 fresh deterministic stdlib verifier (reads only rows_t2271.json).

Recomputes the full divisor scan for all 257 primes p in [201,2000] over every
divisor A>=2 of p-1 (3,011 cells) using
  R_A(p)=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A)
and exception iff R_A>2*[3|A]. Checks every shipped cell, S(p), minimal/ratio
table, the d=2..5 universal envelopes and equality lists, ratio classifications
(including the 1/5=0.2 boundary), sharp d=6..12 hit/miss tables with the named
d=6 failures 223/271/277, and the equality-half divisibility condition.
Prints compact JSON (<6 KB), writes results_t2271.json. No peer code executed.
"""
import collections, json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
EQ = {
    2: [227, 263, 347, 359, 383, 443, 467, 479, 503, 563, 587, 719, 839, 863,
        887, 947, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1427, 1439, 1487,
        1523, 1619, 1823, 1907, 1979],
    3: [223],
    4: [233, 269, 277, 293, 317, 389, 509, 557, 653, 773, 797, 1109, 1229,
        1493, 1637, 1733, 1949, 1997],
    5: [311, 431, 491, 1181],
}
TOT = {2: 257, 3: 127, 4: 126, 5: 63}
HITS_TOTAL = {6: (124, 127), 7: (36, 39), 8: (55, 60), 9: (35, 39),
              10: (50, 63), 11: (17, 22), 12: (40, 61)}
MISS_NAMED = {6: [223, 271, 277], 7: [211, 337, 491],
              8: [233, 241, 409, 577, 761], 9: [433, 523, 541, 577],
              11: [397, 727, 947, 1123, 1409]}


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def distinct_prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1 if d == 2 else 2
    if t > 1: out.append(t)
    return out


def divisors_ge2(n):
    ds = [1]
    for q in distinct_prime_factors(n):
        e = 0; t = n
        while t % q == 0: t //= q; e += 1
        ds = [d * (q ** k) for d in ds for k in range(e + 1)]
    return sorted(d for d in ds if d >= 2)


def R_rootgcd(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def threshold(A):
    return 2 if A % 3 == 0 else 0


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2271.json"), encoding="ascii"))
    assert rows["task"] == "T-2271" and rows["dataonly"] is True
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    fresh_cells = []; fresh_S = {}; fresh_min = {}; R_by = {}
    total_cells = 0; total_orders = 0; a2_clean = 0
    for p in primes:
        sp = []
        for A in divisors_ge2(p - 1):
            r = R_rootgcd(p, A); exc = r > threshold(A)
            R_by[(p, A)] = r
            fresh_cells.append([p, A, r, 1 if exc else 0])
            total_cells += 1
            if exc: sp.append(A)
            elif A == 2: a2_clean += 1
        assert sp and sp[-1] == p - 1
        fresh_S[str(p)] = sp
        m = sp[0]; g = math.gcd(m, p - 1)
        fresh_min[str(p)] = [m, m // g, (p - 1) // g]
        total_orders += len(sp)
    assert total_cells == 3011 and total_orders == 1322 and a2_clean == 257
    assert fresh_cells == rows["cells"]
    assert fresh_S == rows["S"]
    assert fresh_min == rows["min_table"]
    assert rows["scan"]["primes"] == primes and rows["scan"]["divisor_cells"] == 3011
    assert rows["scan"]["split_exception_orders"] == 1322

    # d=2..5 universal envelopes and equality lists.
    env = {}
    for d in (2, 3, 4, 5):
        cand = [p for p in primes if (p - 1) % d == 0]
        hits = [p for p in cand if (p - 1) // d in fresh_S[str(p)]]
        misses = [p for p in cand if (p - 1) // d not in fresh_S[str(p)]]
        eq = [p for p in cand if fresh_S[str(p)][0] == (p - 1) // d]
        assert len(cand) == TOT[d] and len(hits) == TOT[d] and misses == []
        assert eq == EQ[d]
        env[str(d)] = {"candidates": len(cand), "hits": len(hits), "misses": misses,
                       "equality_count": len(eq), "equality_primes": eq}
    # Character-sum verified checks: all cells exceed threshold; small d=5 cells direct.
    for d in (2, 3, 4, 5):
        for p in primes:
            if (p - 1) % d == 0:
                A = (p - 1) // d
                assert R_by[(p, A)] > threshold(A)
    small_d5 = []
    for p in [211, 241, 251]:
        A = (p - 1) // 5
        small_d5.append({"p": p, "A": A, "R_A": R_by[(p, A)],
                         "threshold": threshold(A), "exception": A in fresh_S[str(p)]})
    assert [x["R_A"] for x in small_d5] == [8, 11, 9]
    assert all(x["exception"] for x in small_d5)

    # Ratio classification; 1/5=0.2 is boundary, strictly above 0.2 excludes it.
    ratio_lists = collections.defaultdict(list)
    for p in primes:
        m = fresh_S[str(p)][0]; g = math.gcd(m, p - 1)
        key = f"{m // g}/{(p - 1) // g}"
        ratio_lists[key].append(p)
    ge_02 = {}; gt_02 = {}
    for key, ps in ratio_lists.items():
        a, b = map(int, key.split("/"))
        if a * 5 >= b: ge_02[key] = len(ps)
        if a * 5 > b: gt_02[key] = len(ps)
    assert ge_02 == {"1/2": 31, "1/3": 1, "1/4": 18, "1/5": 4}
    assert gt_02 == {"1/2": 31, "1/3": 1, "1/4": 18}
    for k, d in [("1/2", 2), ("1/3", 3), ("1/4", 4), ("1/5", 5)]:
        assert ratio_lists[k] == EQ[d]
    eqhalf = ratio_lists["1/2"]
    assert len(eqhalf) == 31 and all((p - 1) % 3 and (p - 1) % 4 and (p - 1) % 5 for p in eqhalf)

    # Sharp d=6 cutoff and d=7..12 hit/miss tables.
    sharp = {}
    for d in range(6, 13):
        cand = [p for p in primes if (p - 1) % d == 0]
        hits = [p for p in cand if (p - 1) // d in fresh_S[str(p)]]
        misses = [p for p in cand if (p - 1) // d not in fresh_S[str(p)]]
        assert (len(hits), len(cand)) == HITS_TOTAL[d]
        if d in MISS_NAMED:
            assert misses == MISS_NAMED[d]
        else:
            assert misses == rows["sharp_d6_d12"][str(d)]["misses"]
        entry = {"candidates": len(cand), "hits": len(hits), "misses": misses}
        if d == 6:
            entry["miss_A"] = [(p - 1) // 6 for p in misses]
            entry["miss_R"] = [R_by[(p, (p - 1) // 6)] for p in misses]
            entry["miss_threshold"] = [threshold((p - 1) // 6) for p in misses]
            assert entry["miss_A"] == [37, 45, 46]
            assert entry["miss_R"] == [0, 2, 0]
            assert entry["miss_threshold"] == [0, 2, 0]
        sharp[str(d)] = entry
    assert rows["envelopes_d2_d5"]["5"]["equality_primes"] == EQ[5]
    assert rows["ratio_classification"]["lists"]["1/5"] == EQ[5]
    assert rows["equality_half"]["count"] == 31
    assert rows["small_d5_proof_cells"] == small_d5

    summary = {
        "ok": True, "task": "T-2271",
        "scan": {"primes": 257, "divisor_cells": 3011, "a2_clean_cells": 257,
                 "split_exception_orders": 1322, "cells_matched": 3011,
                 "S_tables_matched": 257, "min_table_matched": 257},
        "d2_d5_envelopes": {
            "2": env["2"], "3": env["3"], "4": env["4"], "5": env["5"],
            "all_misses_zero": True,
            "character_bound": "R_A >= (p-2-3(d-1)-(d-1)(d-2)*sqrt(p))/d^2; exceeds 2 for d=2,3,4 at p>=211 and d=5 at p>256; d=5 p=211,241,251 direct R_A=8,11,9 (thresholds 2,2,0); 0 misses",
            "small_d5_proof_cells": small_d5},
        "ratio_classification": {
            "ge_0.2": ge_02, "gt_0.2": gt_02, "eq_0.2": {"1/5": 4},
            "equality_quarter_primes": EQ[4], "equality_fifth_primes": EQ[5],
            "equality_half_primes": EQ[2], "equality_third_primes": EQ[3],
            "boundary_note": "1/5 equals 0.2 exactly; strictly above 0.2 are 1/2, 1/3, 1/4 only; task wording 'above 0.2' read as 'at or above 0.2' for the four-value classification"},
        "sharp_cutoff_d6_d12": sharp,
        "equality_half": {"count": 31, "all_p_minus_1_not_divisible_by_3_4_5": True},
        "verdict": {
            "outcome": "supports", "all_predictions_matched": True,
            "reason": "d=2..5 envelopes hit 257/257,127/127,126/126,63/63 with zero misses; equality lists d2=31,d3=223,d4=18,d5=4; d6 hits 124/127 failures 223/271/277; d7..12 hits/totals and miss lists match; ratio >=0.2 classes 1/2(31),1/3(1),1/4(18),1/5(4); all 31 half-equality primes have p-1 not divisible by 3,4,5; all 3,011 divisor cells freshly matched.",
            "scope": "uniform independent-unit fold idealisation only; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2271.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
