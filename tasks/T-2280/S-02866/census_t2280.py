#!/usr/bin/env python3
"""T-2280 fresh deterministic stdlib producer (no peer code executed).

Scans every candidate cell (p,d) with p prime in [201,2000], d in [2,20],
d | (p-1) (1,204 cells), A=(p-1)/d, and computes
  R_A(p) = #{u in F_p : u^A = 1 and (u+1)^A = (-1)^A}
         = deg gcd(X^A-1, (X+1)^A-(-1)^A) mod p
(equal because A | p-1, so X^A-1 splits into distinct linear factors over F_p).
t = 2*[3|A], e = R_A - t, exception iff e > 0. Writes compact rows_t2280.json
with all cells, per-d excess/hit/failure tables and complete failure lists.
Uniform independent-unit idealisation only.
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


def R_exact(p, A):
    sign = 1 if A % 2 == 0 else p - 1
    cnt = 0
    for u in range(1, p):
        if pow(u, A, p) == 1 and pow(u + 1, A, p) == sign:
            cnt += 1
    return cnt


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


def main():
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    cells = []; fail_by_d = {d: [] for d in range(2, 21)}
    cand_count = {d: 0 for d in range(2, 21)}
    hits_count = {d: 0 for d in range(2, 21)}
    min_e = {}; max_e = {}
    for p in primes:
        for d in range(2, 21):
            if (p - 1) % d: continue
            cand_count[d] += 1
            A = (p - 1) // d
            R = R_exact(p, A)
            t = 2 if A % 3 == 0 else 0
            e = R - t
            assert e >= 0, (p, d, A, R, t)
            exc = 1 if e > 0 else 0
            cells.append([p, d, A, R, t, e, exc])
            if e > 0: hits_count[d] += 1
            else: fail_by_d[d].append(p)
            min_e[d] = e if d not in min_e else min(min_e[d], e)
            max_e[d] = e if d not in max_e else max(max_e[d], e)
    assert len(cells) == 1204
    assert sum(len(v) for v in fail_by_d.values()) == 184
    for d in range(2, 6): assert len(fail_by_d[d]) == 0
    for d in range(6, 21): assert len(fail_by_d[d]) == FAIL_COUNTS[d]
    for d in range(13, 21): assert sorted(fail_by_d[d]) == FAIL_LISTS_13_20[d]
    assert [min_e[d] for d in range(2, 6)] == [51, 24, 9, 6]
    # Dichotomy on every zero-excess cell.
    for p, d, A, R, t, e, exc in cells:
        if e == 0:
            if t == 0: assert R == 0
            else: assert t == 2 and R == 2

    rows = {
        "task": "T-2280", "dataonly": True,
        "scan": {"primes": primes, "cells": len(cells),
                 "candidate_counts": {str(d): cand_count[d] for d in range(2, 21)},
                 "hit_counts": {str(d): hits_count[d] for d in range(2, 21)},
                 "failure_counts": {str(d): len(fail_by_d[d]) for d in range(2, 21)},
                 "failure_total": 184, "min_e_d2_d5": {str(d): min_e[d] for d in range(2, 6)},
                 "min_e_all": min(min_e.values()), "max_e_all": max(max_e.values())},
        "criterion": "R_A(p)=#{u in F_p: u^A=1 and (u+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A); t=2*[3|A]; e=R_A-t; exception iff e>0",
        "cells": cells,  # [p, d, A, R_A, t, e, exception]
        "failure_lists_by_d": {str(d): sorted(fail_by_d[d]) for d in range(2, 21)},
        "dichotomy": {"all_zero_excess_cells_checked": True,
                      "e0_t0_R0": True, "e0_t2_R2": True,
                      "note": "for 3|A the two universal cube-root close3 pairs give R_A>=2; for 3 not|A R_A>=0, so e>=0 always"},
    }
    out = json.dumps(rows, separators=(",", ":"), sort_keys=True)
    open(os.path.join(HERE, "rows_t2280.json"), "w", encoding="ascii", newline="\n").write(out)
    print("rows bytes", len(out), "cells", len(cells), "failures", sum(len(v) for v in fail_by_d.values()))


if __name__ == "__main__":
    main()
