#!/usr/bin/env python3
"""T-2303 fresh deterministic stdlib verifier (reads only rows_t2303.json).

Recomputes all 3,011 divisor cells (257 primes p in [201,2000], divisors
d of p-1 with 2<=d<=p-1, A=(p-1)/d) and R_A=#{x in F_p: x^A=1 and
(x+1)^A=(-1)^A}. Checks the involution parity law R_A odd iff
2^A=(-1)^A mod p, all counts/moments/tail cells, the complete 260-entry
R_A histogram and per-cell stored parity/excess flags; prints compact JSON
(<6 KB) and writes results_t2303.json.
"""
import collections, json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def divisors(n):
    ds = [1]; t = n; d = 2
    while d * d <= t:
        if t % d == 0:
            e = 0
            while t % d == 0: t //= d; e += 1
            ds = [x * d ** k for x in ds for k in range(e + 1)]
        d += 1 if d == 2 else 2
    if t > 1: ds = [x * t for x in ds] + ds
    return sorted(ds)


def R_root(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2303.json"), encoding="ascii"))
    assert rows["task"] == "T-2303" and rows["dataonly"] is True
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    cells = []; mismatch = 0
    cond = collections.Counter(); fail_hist = collections.Counter()
    R_hist = collections.Counter()
    tail_hits = []; odd_tail = []
    for p in primes:
        for d in divisors(p - 1):
            if d < 2: continue
            A = (p - 1) // d
            R = R_root(p, A); t = 2 if A % 3 == 0 else 0; e = R - t
            assert e >= 0
            exc = 1 if e > 0 else 0
            odd = 1 if R % 2 else 0
            fixed = 1 if pow(2, A, p) == (1 if A % 2 == 0 else p - 1) else 0
            if odd != fixed: mismatch += 1
            cond[(A % 2, fixed)] += 1
            R_hist[R] += 1
            if exc == 0: fail_hist[R] += 1
            if d >= 51 and exc: tail_hits.append([d, p, A, R, t, e])
            if d >= 51 and odd: odd_tail.append([d, p, A, R, t, e])
            cells.append([p, d, A, R, t, e, exc, odd, fixed])
    assert len(cells) == 3011 and mismatch == 0
    assert rows["cells"] == cells
    odd_n = sum(c[7] for c in cells); even_n = 3011 - odd_n
    hits = [c for c in cells if c[6] == 1]; fails = [c for c in cells if c[6] == 0]
    assert (odd_n, even_n) == (281, 2730)
    assert cond == {(0, 1): 184, (0, 0): 1641, (1, 1): 97, (1, 0): 1089}
    assert len(hits) == 1065 and len(fails) == 1946
    assert sum(1 for c in hits if c[7] == 1) == 281
    assert sum(1 for c in hits if c[7] == 0) == 784
    assert all(c[7] == 0 for c in fails)
    assert sum(c[5] % 2 for c in cells) == 281 and sum(c[5] % 2 == 0 for c in cells) == 2730
    assert fail_hist == {0: 1306, 2: 640}
    assert min(c[3] for c in hits) == 3
    assert tail_hits == [[62, 683, 11, 3, 0, 3], [64, 1601, 25, 6, 0, 6]]
    assert odd_tail == [[62, 683, 11, 3, 0, 3]]
    assert len(R_hist) == 260
    for r in [0, 2, 3, 5, 6, 8, 9, 11, 12]:
        want = {0: 1306, 2: 640, 3: 13, 5: 7, 6: 116, 8: 67, 9: 13, 11: 8, 12: 61}[r]
        assert R_hist[r] == want
    max_R = max(R_hist); second_R = sorted(R_hist)[-2]
    max_cell = [c for c in cells if c[3] == max_R][0]
    second_cell = [c for c in cells if c[3] == second_R][0]
    assert max_R == 500 and max_cell[:6] == [1999, 2, 999, 500, 2, 498]
    assert second_R == 498 and second_cell[:6] == [1997, 2, 998, 498, 0, 498]
    sum_R = sum(c[3] for c in cells); sum_e = sum(c[5] for c in cells)
    sum_hit_R = sum(c[3] for c in hits)
    assert (sum_R, sum_e, sum_hit_R) == (103525, 101367, 102245)
    hist_list = [[r, R_hist[r]] for r in sorted(R_hist)]
    assert rows["R_hist"] == hist_list and rows["distinct_R_count"] == 260
    assert rows["parity_counts"]["odd_R"] == 281 and rows["parity_counts"]["even_R"] == 2730
    assert rows["failures"]["R0"] == 1306 and rows["failures"]["R2"] == 640

    summary = {
        "ok": True, "task": "T-2303",
        "scan": {"primes": 257, "cells": 3011, "cells_matched": 3011,
                 "hits": 1065, "failures": 1946},
        "parity_law": {"cells_checked": 3011, "mismatches": 0,
                       "odd_R": 281, "even_R": 2730,
                       "condition_counts": {"even_true": 184, "even_false": 1641,
                                            "odd_true": 97, "odd_false": 1089},
                       "odd_hits": 281, "even_hits": 784, "even_failures": 1946,
                       "e_odd": 281, "e_even": 2730},
        "failures": {"count": 1946, "R0": 1306, "R2": 640, "min_hit_R": 3,
                     "all_failure_R_even": True},
        "tail": {"d_ge_51_hits": tail_hits, "unique_odd_R": odd_tail},
        "moments": {"sum_R": 103525, "sum_e": 101367, "sum_hit_R": 102245,
                    "max_R": 500, "max_cell": [1999, 2, 999, 500, 2, 498],
                    "second_R": 498, "second_cell": [1997, 2, 998, 498, 0, 498]},
        "distinct_R_values": 260,
        "R_hist": hist_list,
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 3,011 divisor cells freshly matched; parity law 3,011/3,011 with 281 odd-R (184 even-A, 97 odd-A) and 2,730 even-R; condition counts 184/1641/97/1089; 281 odd hits + 784 even hits + 1,946 even failures; failure R={0:1306,2:640}; tail hits (62,683,11,3,0,3) and (64,1601,25,6,0,6) with unique odd tail cell; 260-value histogram exact; sums R=103,525 e=101,367 hitR=102,245; max R=500 at (2,1999,999), second 498 at (2,1997,998).",
                    "scope": "uniform independent-unit fold idealisation only; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2303.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
