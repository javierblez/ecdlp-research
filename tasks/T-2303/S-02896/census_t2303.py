#!/usr/bin/env python3
"""T-2303 fresh deterministic stdlib producer (no peer code executed).

Scans all 3,011 divisor cells: p prime in [201,2000], divisors d of p-1 with
2 <= d <= p-1, A=(p-1)/d, and computes
  R_A(p) = #{x in F_p : x^A=1 and (x+1)^A=(-1)^A}
         = deg gcd(X^A-1, (X+1)^A-(-1)^A) mod p
(A | p-1, so X^A-1 splits into distinct linear factors over F_p).
t = 2*[3|A], e = R_A - t. Checks the fixed-point involution parity law
R_A odd iff 2^A = (-1)^A mod p on all cells, ships flags and the complete
260-value R histogram in compact rows_t2303.json. Uniform independent-unit
idealisation only.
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
    primes = [p for p in range(201, 2001) if is_prime(p)]
    assert len(primes) == 257
    cells = []
    mismatch = 0
    cond_counts = collections.Counter()
    odd_R = even_R = odd_hits = even_hits = even_fails = 0
    e_odd = e_even = 0
    fail_hist = collections.Counter(); hit_hist = collections.Counter()
    R_hist = collections.Counter()
    tail_hits = []; odd_tail = []
    for p in primes:
        for d in divisors(p - 1):
            if d < 2: continue
            A = (p - 1) // d
            R = R_root(p, A)
            t = 2 if A % 3 == 0 else 0
            e = R - t
            assert e >= 0
            exc = 1 if e > 0 else 0
            odd = 1 if R % 2 == 1 else 0
            fixed = 1 if pow(2, A, p) == (1 if A % 2 == 0 else p - 1) else 0
            if odd != fixed: mismatch += 1
            cond_counts[(A % 2, fixed)] += 1
            R_hist[R] += 1
            if odd: odd_R += 1
            else: even_R += 1
            if e % 2: e_odd += 1
            else: e_even += 1
            if exc:
                hit_hist[R] += 1
                if odd: odd_hits += 1
                else: even_hits += 1
            else:
                fail_hist[R] += 1
                if not odd: even_fails += 1
            if d >= 51 and exc:
                tail_hits.append([d, p, A, R, t, e])
            if d >= 51 and odd:
                odd_tail.append([d, p, A, R, t, e])
            cells.append([p, d, A, R, t, e, exc, odd, fixed])
    assert len(cells) == 3011 and mismatch == 0
    assert odd_R == 281 and even_R == 2730
    assert cond_counts[(0, 1)] == 184 and cond_counts[(0, 0)] == 1641
    assert cond_counts[(1, 1)] == 97 and cond_counts[(1, 0)] == 1089
    assert sum(c[6] for c in cells) == 1065 and len(cells) - 1065 == 1946
    assert odd_hits == 281 and even_hits == 784 and even_fails == 1946
    assert e_odd == 281 and e_even == 2730
    assert fail_hist == {0: 1306, 2: 640}
    assert min(hit_hist) == 3 and all(r % 2 == 0 for r in fail_hist)
    assert len(R_hist) == 260
    assert tail_hits == [[62, 683, 11, 3, 0, 3], [64, 1601, 25, 6, 0, 6]]
    assert odd_tail == [[62, 683, 11, 3, 0, 3]]
    max_R = max(R_hist); max_cell = [c for c in cells if c[3] == max_R][0]
    second_R = sorted(R_hist)[-2]; second_cell = [c for c in cells if c[3] == second_R][0]
    assert max_R == 500 and max_cell[:6] == [1999, 2, 999, 500, 2, 498]
    assert second_R == 498 and second_cell[:6] == [1997, 2, 998, 498, 0, 498]
    sum_R = sum(c[3] for c in cells); sum_e = sum(c[5] for c in cells)
    sum_hit_R = sum(c[3] for c in cells if c[6] == 1)
    assert (sum_R, sum_e, sum_hit_R) == (103525, 101367, 102245)
    # Verify histogram moments.
    assert sum(R_hist.values()) == 3011 and sum(r * n for r, n in R_hist.items()) == sum_R

    hist_list = [[r, R_hist[r]] for r in sorted(R_hist)]
    rows = {
        "task": "T-2303", "dataonly": True,
        "scan": {"primes": primes, "cells": 3011, "hits": 1065, "failures": 1946,
                 "odd_R": 281, "even_R": 2730,
                 "condition_counts": {"even_true": 184, "even_false": 1641,
                                      "odd_true": 97, "odd_false": 1089}},
        "criterion": "R_A=#{x in F_p: x^A=1 and (x+1)^A=(-1)^A}=deg gcd(X^A-1,(X+1)^A-(-1)^A); t=2*[3|A]; e=R_A-t",
        "parity_law": {"cells_checked": 3011, "mismatches": 0,
                       "theorem": "sigma(x)=-1-x is an involution of S_A with unique fixed point x=-1/2; R_A odd iff 2^A=(-1)^A mod p iff chi(2)=chi(-1)"},
        "cells": cells,  # [p,d,A,R,t,e,exc,odd_R,fixed_point_condition]
        "failures": {"count": 1946, "R0": 1306, "R2": 640, "min_hit_R": 3,
                     "R_distribution": {str(k): v for k, v in sorted(fail_hist.items())}},
        "parity_counts": {"odd_R": 281, "even_R": 2730, "odd_hits": 281,
                          "even_hits": 784, "even_failures": 1946,
                          "e_odd": 281, "e_even": 2730},
        "tail": {"d_ge_51_hits": tail_hits, "unique_odd_R": odd_tail},
        "moments": {"sum_R": sum_R, "sum_e": sum_e, "sum_hit_R": sum_hit_R,
                    "max_R": max_R, "max_cell": max_cell[:6],
                    "second_R": second_R, "second_cell": second_cell[:6]},
        "R_hist": hist_list,
        "distinct_R_count": len(hist_list),
    }
    out = json.dumps(rows, separators=(",", ":"), sort_keys=True)
    open(os.path.join(HERE, "rows_t2303.json"), "w", encoding="ascii", newline="\n").write(out)
    print("rows bytes", len(out), "cells", len(cells), "distinct R", len(hist_list))


if __name__ == "__main__":
    main()
