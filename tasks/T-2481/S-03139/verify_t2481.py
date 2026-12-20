#!/usr/bin/env python3
"""
T-2481 (R64.1) Independent Pure-Python Stdlib Verifier:
Exact rational (Fraction) checks of the finite-r threshold k-of-m multi-target GGM lower bound:
1. Exact r^(m - k) pinned-fiber cardinalities by exhaustive enumeration over (ZMod r)^m
   for r in {5, 7}, 1 <= k <= m <= 4.
2. Exact r^(m - d) rank-d linear-collision affine subspace cardinalities by exhaustive enumeration
   over (ZMod 5)^4 (all ranks d in {0, 1, 2, 3, 4}).
3. Exact rational bound P_bound(r, m, k, t) = (sum_{d=0}^k C(M, d)) / r^k (M = C(t+m+1, 2))
   across ALL r in {5, 7, 11, 101}, 1 <= k <= m <= 5, and t in {0, 1, 2, 4, 8, 16}:
   - Exact Shoup specialization at k=1, m=1: P_bound == (1 + C(t+2, 2)) / r.
   - Exact Pascal recurrence S(M+1, s+1) == S(M, s+1) + S(M, s).
   - Exact binomial-tail upper bound P_bound <= (3*M / (k*r))^k whenever k <= M.
   - Exact query-barrier check: for eps = 1/2 (valid since 2/r < 1/2 for all r >= 5), every (r, m, k, t)
     with P_bound >= 1/2 satisfies M >= (1/6)*k*r and (t + m + 1)^2 >= (1/3)*k*r!

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction


def binom_prefix(M: int, k: int) -> int:
    return sum(math.comb(M, d) for d in range(k + 1))


def check_pinned_fibers():
    checked = 0
    for r in (5, 7):
        for m in range(1, 5):
            # Enumerate all r^m vectors when r^m <= 2401
            space = list(itertools.product(range(r), repeat=m))
            for k in range(1, m + 1):
                I = tuple(range(k))
                g = tuple((i + 1) % r for i in range(m))
                cnt = sum(1 for v in space if all(v[i] == g[i] for i in I))
                assert cnt == r ** (m - k)
                checked += 1
    return checked


def check_rank_d_collision_subspaces():
    r, m = 5, 4
    space = list(itertools.product(range(r), repeat=m))
    # Explicit full-rank rows in (ZMod 5)^4: e_0 + e_1, e_1 + 2*e_2, e_2 + 3*e_3, e_3
    rows = [
        (1, 1, 0, 0),
        (0, 1, 2, 0),
        (0, 0, 1, 3),
        (0, 0, 0, 1),
    ]
    b_vals = (2, 4, 1, 3)
    ranks_ok = 0
    for d in range(m + 1):
        sub_rows = rows[:d]
        sub_b = b_vals[:d]
        cnt = sum(
            1
            for v in space
            if all(sum(row[j] * v[j] for j in range(m)) % r == bi for row, bi in zip(sub_rows, sub_b))
        )
        assert cnt == r ** (m - d)
        ranks_ok += 1
    return ranks_ok


def check_grid_bounds():
    primes = (5, 7, 11, 101)
    ts = (0, 1, 2, 4, 8, 16)
    cells_checked = 0
    shoup_checked = 0
    tail_checked = 0
    barrier_cells = 0
    eps = Fraction(1, 2)

    for r in primes:
        assert Fraction(2, r) < eps
        for m in range(1, 6):
            for k in range(1, m + 1):
                for t in ts:
                    M = math.comb(t + m + 1, 2)
                    bp = binom_prefix(M, k)
                    bound = Fraction(bp, r ** k)
                    # Pascal check
                    assert binom_prefix(M + 1, k) == bp + binom_prefix(M, k - 1)
                    # Shoup k=1, m=1 exact specialization
                    if k == 1 and m == 1:
                        shoup = Fraction(1 + math.comb(t + 2, 2), r)
                        assert bound == shoup
                        shoup_checked += 1
                    # Binomial-tail bound for k <= M
                    if k <= M:
                        assert bound <= Fraction(3 * M, k * r) ** k
                        tail_checked += 1
                    # Query-barrier corollary check at eps = 1/2
                    if bound >= eps:
                        assert Fraction(M) >= (eps / 3) * k * r
                        assert Fraction((t + m + 1) ** 2) >= (2 * eps / 3) * k * r
                        barrier_cells += 1
                    cells_checked += 1

    return {
        "cells_checked": cells_checked,
        "shoup_checked": shoup_checked,
        "tail_checked": tail_checked,
        "barrier_cells": barrier_cells,
    }


def main():
    t0 = time.perf_counter()
    pinned_ok = check_pinned_fibers()
    ranks_ok = check_rank_d_collision_subspaces()
    grid = check_grid_bounds()

    all_ok = (
        pinned_ok == 20
        and ranks_ok == 5
        and grid["cells_checked"] == 360
        and grid["shoup_checked"] == 24
        and grid["barrier_cells"] > 0
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "pinned_fibers_ok": pinned_ok,
        "rank_d_subspaces_ok": ranks_ok,
        **grid,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
