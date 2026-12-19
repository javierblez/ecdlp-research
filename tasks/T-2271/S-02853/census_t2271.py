#!/usr/bin/env python3
"""T-2271 fresh deterministic stdlib producer (no peer code executed).

Scans all 257 primes p in [201,2000] over every divisor A>=2 of p-1
(3,011 divisor cells). For each cell
  R_A(p) = #{u in F_p : u^A = 1 and (u+1)^A = (-1)^A}
         = deg gcd(X^A-1, (X+1)^A - (-1)^A) over F_p,
and A is a split exception order iff R_A(p) > 2*[3|A]. S(p) is the sorted
exception order set and m(p)=min S(p). Writes compact rows_t2271.json with
the divisor cells, S(p), minimal-order/ratio table, d=2..5 universal
envelopes and equality lists, sharp d=6..12 hit/miss tables, and ratio
classification. Uniform independent-unit idealisation only.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))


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


def R_exact(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def threshold(A):
    return 2 if A % 3 == 0 else 0


# Expected equality lists from the task's pre-registered predictions.
EQ2 = [227, 263, 347, 359, 383, 443, 467, 479, 503, 563, 587, 719, 839, 863,
       887, 947, 983, 1019, 1187, 1283, 1307, 1319, 1367, 1427, 1439, 1487,
       1523, 1619, 1823, 1907, 1979]
EQ3 = [223]
EQ4 = [233, 269, 277, 293, 317, 389, 509, 557, 653, 773, 797, 1109, 1229,
       1493, 1637, 1733, 1949, 1997]
EQ5 = [311, 431, 491, 1181]
MISS = {6: [223, 271, 277], 7: [211, 337, 491],
        8: [233, 241, 409, 577, 761], 9: [433, 523, 541, 577],
        11: [397, 727, 947, 1123, 1409]}
HITS_TOTAL = {6: (124, 127), 7: (36, 39), 8: (55, 60), 9: (35, 39),
              10: (50, 63), 11: (17, 22), 12: (40, 61)}


def main():
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    cells = []; S = {}; min_table = {}; R_by = {}
    total_cells = 0; total_orders = 0; a2_clean = 0
    for p in primes:
        sp = []
        for A in divisors_ge2(p - 1):
            r = R_exact(p, A); exc = r > threshold(A)
            R_by[(p, A)] = r
            cells.append([p, A, r, 1 if exc else 0])
            total_cells += 1
            if exc: sp.append(A)
            elif A == 2: a2_clean += 1
        assert sp and sp[-1] == p - 1
        S[str(p)] = sp
        m = sp[0]; g = math.gcd(m, p - 1)
        min_table[str(p)] = [m, m // g, (p - 1) // g]
        total_orders += len(sp)
    assert total_cells == 3011 and total_orders == 1322 and a2_clean == 257

    # d=2..5 universal envelopes and equality lists.
    env = {}
    expected_eq = {2: EQ2, 3: EQ3, 4: EQ4, 5: EQ5}
    totals_d = {2: 257, 3: 127, 4: 126, 5: 63}
    for d in (2, 3, 4, 5):
        cand = [p for p in primes if (p - 1) % d == 0]
        hits = [p for p in cand if (p - 1) // d in S[str(p)]]
        eq = [p for p in cand if S[str(p)][0] == (p - 1) // d]
        misses = [p for p in cand if (p - 1) // d not in S[str(p)]]
        assert len(cand) == totals_d[d] and len(hits) == totals_d[d] and not misses
        assert eq == expected_eq[d]
        env[str(d)] = {"candidates": len(cand), "hits": len(hits), "misses": misses,
                       "equality_count": len(eq), "equality_primes": eq}

    # Sharp d=6 cutoff and d=7..12 hit/miss tables.
    sharp = {}
    for d in range(6, 13):
        cand = [p for p in primes if (p - 1) % d == 0]
        hits = [p for p in cand if (p - 1) // d in S[str(p)]]
        misses = [p for p in cand if (p - 1) // d not in S[str(p)]]
        assert (len(hits), len(cand)) == HITS_TOTAL[d], (d, len(hits), len(cand))
        if d in MISS:
            assert misses == MISS[d], (d, misses)
        entry = {"candidates": len(cand), "hits": len(hits), "misses": misses}
        if d == 6:
            entry["miss_A"] = [(p - 1) // 6 for p in misses]
            entry["miss_R"] = [R_by[(p, (p - 1) // 6)] for p in misses]
            entry["miss_threshold"] = [threshold((p - 1) // 6) for p in misses]
        sharp[str(d)] = entry

    # Ratio classification; note 1/5=0.2 is the boundary, not strictly above 0.2.
    ratio_lists = {}
    for p in primes:
        m = S[str(p)][0]; g = math.gcd(m, p - 1)
        key = f"{m // g}/{(p - 1) // g}"
        ratio_lists.setdefault(key, []).append(p)
    ge_02 = {}; gt_02 = {}
    for key, ps in ratio_lists.items():
        a, b = map(int, key.split("/"))
        if a * 5 >= b: ge_02[key] = len(ps)
        if a * 5 > b: gt_02[key] = len(ps)
    assert ge_02 == {"1/2": 31, "1/3": 1, "1/4": 18, "1/5": 4}, ge_02
    assert gt_02 == {"1/2": 31, "1/3": 1, "1/4": 18}, gt_02
    assert ratio_lists["1/2"] == EQ2 and ratio_lists["1/3"] == EQ3
    assert ratio_lists["1/4"] == EQ4 and ratio_lists["1/5"] == EQ5
    eqhalf = ratio_lists["1/2"]
    assert len(eqhalf) == 31
    assert all((p - 1) % 3 and (p - 1) % 4 and (p - 1) % 5 for p in eqhalf)

    # Small d=5 primes below the character-bound threshold (p<=256).
    small_d5 = [211, 241, 251]
    small_d5_rows = []
    for p in small_d5:
        A = (p - 1) // 5
        small_d5_rows.append({"p": p, "A": A, "R_A": R_by[(p, A)],
                              "threshold": threshold(A), "exception": A in S[str(p)]})
        assert A in S[str(p)]

    rows = {
        "task": "T-2271", "dataonly": True,
        "scan": {"primes": primes, "divisor_cells": total_cells,
                 "a2_clean_cells": a2_clean, "split_exception_orders": total_orders},
        "criterion": "R_A(p)=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A); exception iff R_A>2*[3|A]",
        "cells": cells,
        "S": S,
        "min_table": min_table,
        "envelopes_d2_d5": env,
        "sharp_d6_d12": sharp,
        "ratio_classification": {
            "ge_0.2": ge_02, "gt_0.2": gt_02, "eq_0.2": {"1/5": 4},
            "lists": {k: ratio_lists[k] for k in ["1/2", "1/3", "1/4", "1/5"]},
            "note": "1/5 equals 0.2 exactly (boundary); strictly above 0.2 are 1/2, 1/3 and 1/4 only. The task wording 'above 0.2' appears to mean 'at or above 0.2'; both classifications are reported."},
        "equality_half": {"count": 31, "primes": eqhalf,
                          "all_p_minus_1_not_divisible_by_3_4_5": True},
        "small_d5_proof_cells": small_d5_rows,
    }
    out = json.dumps(rows, separators=(",", ":"), sort_keys=True)
    open(os.path.join(HERE, "rows_t2271.json"), "w", encoding="ascii", newline="\n").write(out)
    print("rows bytes", len(out), "cells", total_cells, "orders", total_orders)


if __name__ == "__main__":
    main()
