#!/usr/bin/env python3
"""T-2296 fresh deterministic stdlib verifier (reads only rows_t2296.json).

Recomputes all 1,623 candidate cells p in [201,2000], d in [2,50], d|(p-1),
A=(p-1)/d: R_A=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}, t=2*[3|A], e=R_A-t.
Verifies the cyclotomic coset identity via primitive roots on every cell, the
d=2,3,4 closed forms, the exact Jacobi-sum bound on every cell, p*(d) for
d=2..7, small d=5 cells, d=6 failures, per-d d=21..50 counts/hits/failure
lists, zero-hit d-values, dichotomy totals and minimum hit excess 3 at 19
cells. Prints compact JSON (<6 KB), writes results_t2296.json.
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


def prime_factors(n):
    out = []; d = 2; t = n
    while d * d <= t:
        if t % d == 0:
            out.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: out.append(t)
    return out


def primitive_root(p):
    fac = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise RuntimeError


def R_root(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


def jacobi_bound_ok(p, d, A, R):
    c = p - 2 * d if A % 2 == 0 else p
    L = abs(d * d * R - c)
    if L <= d - 1: return True
    coef = (d - 1) * (d - 2)
    return (L - (d - 1)) ** 2 <= coef * coef * p


def p_star(d):
    lo, hi = 0.0, 1e6
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        val = mid - 2 * d - (d - 1) * ((d - 2) * math.sqrt(mid) + 1) - 2 * d * d
        if val < 0: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)


def main():
    rows = json.load(open(os.path.join(HERE, "rows_t2296.json"), encoding="ascii"))
    assert rows["task"] == "T-2296" and rows["dataonly"] is True
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    # Primitive roots and discrete-log tables for the coset identity.
    logs = {}
    for p in primes:
        g = primitive_root(p)
        lg = [0] * p; x = 1
        for e in range(p - 1):
            lg[x] = e; x = x * g % p
        logs[p] = lg
    cells = []; by_d = collections.defaultdict(list); fail_d = collections.defaultdict(list)
    coset_bad = 0; bound_bad = 0; cf_bad = 0
    cf_counts = collections.Counter()
    for p in primes:
        lg = logs[p]
        for d in range(2, 51):
            if (p - 1) % d: continue
            A = (p - 1) // d; R = R_root(p, A)
            t = 2 if A % 3 == 0 else 0; e = R - t
            assert e >= 0
            exc = 1 if e > 0 else 0
            # Coset identity
            target = 0 if A % 2 == 0 else d // 2
            cc = sum(1 for u in range(1, p) if lg[u] % d == 0 and u + 1 < p and lg[u + 1] % d == target)
            if cc != R: coset_bad += 1
            if not jacobi_bound_ok(p, d, A, R): bound_bad += 1
            # Closed forms
            if d == 2:
                cf_counts[2] += 1
                pred = (p - 5) // 4 if A % 2 == 0 else (p + 1) // 4
                if pred != R: cf_bad += 1
            elif d == 3:
                cf_counts[3] += 1
                found = None; M = 1
                while 27 * M * M < 4 * p:
                    v = 4 * p - 27 * M * M; L = math.isqrt(v)
                    if L * L == v:
                        if L % 3 == 2: L = -L
                        if L % 3 == 1: found = L; break
                    M += 1
                if found is not None and (p - 8 + found) % 9 == 0 and (p - 8 + found) // 9 == R: pass
                else: cf_bad += 1
            elif d == 4:
                cf_counts[4] += 1
                found = None
                for b in range(2, p, 2):
                    if b * b >= p: break
                    v = p - b * b; a = math.isqrt(v)
                    if a * a == v:
                        if a % 4 == 3: a = -a
                        if a % 4 == 1: found = a; break
                if found is not None:
                    val = (p - 11 - 6 * found) if A % 2 == 0 else (p + 1 - 6 * found)
                    if val % 16 != 0 or val // 16 != R: cf_bad += 1
                else: cf_bad += 1
            rec = (p, A, R, t, e, exc)
            cells.append((p, d, A, R, t, e, exc))
            by_d[d].append(rec)
            if not exc: fail_d[d].append([p, A, R, t])
    assert len(cells) == 1623
    assert coset_bad == 0 and bound_bad == 0 and cf_bad == 0
    assert cf_counts == {2: 257, 3: 127, 4: 126}
    assert rows["cells"] == [list(c) for c in cells]
    hits = [c for c in cells if c[6] == 1]
    assert len(hits) == 1063 and sum(len(v) for v in fail_d.values()) == 560
    assert rows["scan"]["cells"] == 1623 and rows["scan"]["hits"] == 1063 and rows["scan"]["failures"] == 560
    per_d = [[len(by_d[d]), len(fail_d[d]), sum(c[5] for c in by_d[d])] for d in range(21, 51)]
    for i, d in enumerate(range(21, 51)):
        assert rows["scan"]["per_d_2_to_50"][str(d)] == per_d[i]
    zero_hit = [d for d in range(21, 51) if all(c[5] == 0 for c in by_d[d])]
    assert zero_hit == [29, 33, 35, 37, 40, 41, 42, 43, 45, 46, 47, 49, 50]
    hits_21 = {}
    for d in range(21, 51):
        hh = [[c[0], c[1], c[2], c[3]] for c in by_d[d] if c[5] == 1]
        if hh:
            hits_21[str(d)] = hh
            assert rows["hit_cells_d21_50"][str(d)] == hh
    assert set(rows["hit_cells_d21_50"]) == set(hits_21)
    assert sum(len(v) for v in hits_21.values()) == 43
    for d in range(21, 51):
        fl = sorted(x[0] for x in fail_d[d])
        assert rows["failure_lists_d21_50"][str(d)] == fl
    assert rows["zero_hit_d21_50"] == zero_hit
    # Dichotomy
    dich_all = collections.Counter((c[3], c[4]) for c in cells if c[6] == 0)
    dich_21 = collections.Counter((c[2], c[3]) for d in range(21, 51) for c in by_d[d] if c[5] == 0)
    assert set(dich_all) == {(0, 0), (2, 2)}
    assert dich_all[(0, 0)] == 320 and dich_all[(2, 2)] == 240
    assert dich_21 == {(0, 0): 221, (2, 2): 155}
    # Minimum hit excess and 19 cells
    min_e = min(c[5] for c in hits)
    assert min_e == 3
    min3 = sorted([[c[1], c[0], c[2], c[3], c[4]] for c in hits if c[5] == 3])
    assert len(min3) == 19 and rows["min_hit_excess"]["cells"] == min3
    assert sum(1 for x in min3 if x[0] >= 21) == 6
    # Bound thresholds, small d=5 cells, d=6 failures
    pstars = {str(d): round(p_star(d), 1) for d in range(2, 8)}
    assert pstars == {"2": 13.0, "3": 38.4, "4": 104.3, "5": 256.0,
                      "6": 564.0, "7": 1123.6}
    small_d5 = [[p, (p - 1) // 5, R_root(p, (p - 1) // 5),
                 2 if ((p - 1) // 5) % 3 == 0 else 0]
                for p in primes if (p - 1) % 5 == 0 and p <= 256]
    assert small_d5 == [[211, 42, 8, 2], [241, 48, 11, 2], [251, 50, 9, 0]]
    assert all(r > t for _, _, r, t in small_d5)
    d6_fail = sorted([list(x) for x in fail_d[6]])
    assert d6_fail == [[223, 37, 0, 0], [271, 45, 2, 2], [277, 46, 0, 0]]

    summary = {
        "ok": True, "task": "T-2296",
        "scan": {"primes": 257, "cells": 1623, "cells_matched": 1623,
                 "hits": 1063, "failures": 560, "primes_verified": 257},
        "per_d_21_50": [[d, per_d[d - 21][0], per_d[d - 21][1], per_d[d - 21][2]]
                        for d in range(21, 51)],
        "zero_hit_d21_50": zero_hit,
        "hit_cells_d21_50": hits_21,
        "failure_lists_d21_50": {str(d): sorted(x[0] for x in fail_d[d]) for d in range(21, 51)},
        "dichotomy": {"all": {"R0_t0": 320, "R2_t2": 240, "other": 0},
                      "d21_50": {"R0_t0": 221, "R2_t2": 155, "other": 0}},
        "min_hit_excess": {"value": 3, "count": 19, "d21_50_count": 6, "cells": min3},
        "cyclotomic_identity": {"cells_checked": 1623, "mismatches": 0},
        "closed_forms": {"d2_cells": 257, "d3_cells": 127, "d4_cells": 126, "mismatches": 0},
        "jacobi_bound": {"cells_checked": 1623, "violations": 0,
                         "p_star_d2_d7": pstars, "small_d5_cells": small_d5,
                         "d6_failures": d6_fail},
        "verdict": {"outcome": "supports", "all_predictions_matched": True,
                    "reason": "all 1,623 candidate cells freshly scanned: 1,063 hits, 560 failures (d2..5 zero, margins 51,24,9,6; d21..50 419 cells/376 failures/43 hits in the 30 pre-registered per-d counts); complete d21..50 failure lists and 43 hit cells match; coset identity 1,623/1,623; d2/3/4 closed forms 257/127/126 exact; Jacobi bound 0 violations; dichotomy 320/240 (221/155 in d21..50); minimum hit excess 3 at 19 cells (6 in d21..50).",
                    "scope": "uniform independent-unit fold idealisation only; data-only; no walk simulation; no wall-clock or o(sqrt(r)) claim"},
    }
    out = json.dumps(summary, separators=(",", ":"), sort_keys=True)
    assert len(out) < 6000, len(out)
    open(os.path.join(HERE, "results_t2296.json"), "w", encoding="ascii", newline="\n").write(out)
    print(out)


if __name__ == "__main__":
    main()
