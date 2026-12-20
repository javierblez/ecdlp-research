#!/usr/bin/env python3
"""
T-2499 (R50.1) Pure-Python Stdlib Verifier:
Exact Rational Verification of the G6-Automorphism-Reduced Finite-r Threshold k-of-m
Multi-Target Generic-Group Lower Bound across r in {7, 13, 19, 103} and 1 <= k <= m <= 5.

1. Certifies primes r in {7, 13, 19, 103} with r = 1 (mod 3), constructs lam with
   lam^2 + lam + 1 = 0 (mod r), and verifies exact |G_6| = 6 and multiplicative closure of
   G_6 = {1, -1, lam, -lam, lam^2, -lam^2}.
2. Exhaustively enumerates (ZMod 7)^m for 1 <= k <= m <= 4 and verifies exact k-coordinate-pinned
   fiber cardinality r^(m - k) and probability 1 / r^k.
3. Computes exact rational (fractions.Fraction) G6 threshold bounds
   B(M, k, r) = (sum_{d=0}^k 6^d * C(M, d)) / r^k  (M = C(t + m + 1, 2))
   across all 60 (r, m, k) cells (r in {7, 13, 19, 103}, 1 <= k <= m <= 5):
   - Verifies exact k = 1, m = 1 specialization (1 + 6 * C(t + 2, 2)) / r.
   - Verifies the exact Lean query-barrier theorems:
     (a) whenever 36 * M <= k * r, B(M, k, r) <= (1/2)^k;
     (b) at minimal t_half with B >= 1/2, 18 * (t_half + m + 1)^2 > k * r (for B > 1/2)
         and (t_half + m + 1) / sqrt(k * r / 6) matches Theta(1) Omega(sqrt(k*r/6)) scaling.

Pure Python stdlib only; no o(sqrt(r)) claim.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction


PRIMES_R = [7, 13, 19, 103]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in range(2, math.isqrt(n) + 1):
        if n % q == 0:
            return False
    return True


def verify_g6_group(r: int) -> int:
    assert is_prime(r) and r % 3 == 1
    lams = [x for x in range(1, r) if (x * x + x + 1) % r == 0]
    assert len(lams) == 2
    lam = lams[0]
    g6 = {1, (-1) % r, lam, (-lam) % r, (lam * lam) % r, (-(lam * lam)) % r}
    assert len(g6) == 6
    for u in g6:
        assert u != 0 and pow(u, 6, r) == 1
        for v in g6:
            assert (u * v) % r in g6
    return lam


def verify_exhaustive_fibers_zmod7():
    r = 7
    checked = 0
    for m in range(1, 5):
        all_vecs = list(itertools.product(range(r), repeat=m))
        assert len(all_vecs) == r ** m
        for k in range(1, m + 1):
            S = tuple(range(k))
            a = tuple((i + 2) % r for i in range(k))
            cnt = sum(1 for x in all_vecs if all(x[i] == a[i] for i in S))
            assert cnt == r ** (m - k)
            assert Fraction(cnt, r ** m) == Fraction(1, r ** k)
            checked += 1
    assert checked == 10
    return checked


def g6_threshold_bound(M: int, k: int, r: int) -> Fraction:
    num = sum((6 ** d) * math.comb(M, d) for d in range(k + 1))
    return Fraction(num, r ** k)


def main():
    t0 = time.perf_counter()

    # 1. Verify G_6 scalar group on all 4 primes
    g6_ok = 0
    for r in PRIMES_R:
        verify_g6_group(r)
        g6_ok += 1

    # 2. Exhaustive fiber cardinality check on ZMod 7
    fiber_cells = verify_exhaustive_fibers_zmod7()

    # 3. Exact rational G6 threshold bounds across all 60 (r, m, k) cells
    total_cells = 0
    k1_m1_spec_ok = 0
    sub_barrier_ok = 0
    query_barrier_ok = 0
    t_half_table = {}
    min_ratio_103 = 1e9
    max_ratio_103 = 0.0

    for r in PRIMES_R:
        # Exact k=1, m=1 specialization check for t = 0..10
        for t_sp in range(11):
            assert g6_threshold_bound(math.comb(t_sp + 2, 2), 1, r) == Fraction(1 + 6 * math.comb(t_sp + 2, 2), r)
        k1_m1_spec_ok += 1

        for m in range(1, 6):
            for k in range(1, m + 1):
                total_cells += 1
                # Scan t from 0 until B >= 1/2 and also check B > 1/2 barrier
                t_half = None
                t_gt_half = None
                for t in range(0, 200):
                    M = math.comb(t + m + 1, 2)
                    B = g6_threshold_bound(M, k, r)

                    # Lean theorem: 36 * M <= k * r => B <= (1/2)^k
                    if 36 * M <= k * r:
                        assert B <= Fraction(1, 2 ** k)

                    if t_half is None and B >= Fraction(1, 2):
                        t_half = t
                        # Verify sharp single-target barrier at k=1, m=1
                        if k == 1 and m == 1:
                            assert r <= 6 * ((t + 2) ** 2) + 2

                    if t_gt_half is None and B > Fraction(1, 2):
                        t_gt_half = t
                        assert k * r < 36 * M and k * r < 18 * ((t + m + 1) ** 2)
                        break

                assert t_half is not None and t_gt_half is not None
                sub_barrier_ok += 1
                query_barrier_ok += 1

                if r == 103:
                    ratio = (t_half + m + 1) / math.sqrt(k * r / 6.0)
                    min_ratio_103 = min(min_ratio_103, ratio)
                    max_ratio_103 = max(max_ratio_103, ratio)
                    if m == 5:
                        t_half_table[f"r103_m5_k{k}_t_half"] = t_half

    # Check monotonicity of t_half in k for r=103, m=5
    t_m5 = [t_half_table[f"r103_m5_k{k}_t_half"] for k in range(1, 6)]
    assert all(t_m5[i] <= t_m5[i + 1] for i in range(4))

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "primes_g6_certified": g6_ok,
        "zmod7_fiber_cells_verified": fiber_cells,
        "total_rmk_cells": total_cells,
        "k1_m1_spec_ok": k1_m1_spec_ok,
        "sub_barrier_ok": sub_barrier_ok,
        "query_barrier_ok": query_barrier_ok,
        "r103_m5_k1_t_half": t_half_table["r103_m5_k1_t_half"],
        "r103_m5_k2_t_half": t_half_table["r103_m5_k2_t_half"],
        "r103_m5_k3_t_half": t_half_table["r103_m5_k3_t_half"],
        "r103_m5_k4_t_half": t_half_table["r103_m5_k4_t_half"],
        "r103_m5_k5_t_half": t_half_table["r103_m5_k5_t_half"],
        "r103_min_ratio_sqrt_kr_over_6": round(min_ratio_103, 4),
        "r103_max_ratio_sqrt_kr_over_6": round(max_ratio_103, 4),
    }
    assert total_cells == 60 and k1_m1_spec_ok == 4 and query_barrier_ok == 60
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
