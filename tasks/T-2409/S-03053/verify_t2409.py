#!/usr/bin/env python3
"""
Pure-Python stdlib companion verifier for CostSensitiveHeavyAtomECDLP.lean (T-2409):
1. Exact Fraction verification of prefix-cost vs survival-probability equivalence and the
   disjoint-atom benchmark m=3, p=(3/10, 3/10, 3/10), w=(1, 1, 1), C=10 -> 31/10 = 3.10.
2. Brute-force verification over ALL m! permutations (m in {2, 3, 4, 5}) confirming exact
   adjacent-swap identity, exact pairwise-inversion regret formula, and global optimality
   of decreasing p_i/w_i (Smith's rule), plus exact unit-cost T-2394 recovery.
3. Exact finite adaptive decision-tree DP over all 2^m checked subsets verifying the
   check-vs-fallback threshold and unconditional tailMass*C floor.
4. Exact residual Shoup generic-group bound (1 + C(T+2, 2))/(r - m) and sqrt((r-m)/2) <= T+2.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction


def weighted_expected_work(p: list[Fraction], w: list[Fraction], perm: tuple[int, ...], C: Fraction) -> Fraction:
    m = len(p)
    tail = Fraction(1, 1) - sum(p)
    pref = Fraction(0, 1)
    acc = Fraction(0, 1)
    for idx in perm:
        pref += w[idx]
        acc += p[idx] * pref
    return acc + tail * (sum(w) + C)


def survival_expected_work(p: list[Fraction], w: list[Fraction], perm: tuple[int, ...], C: Fraction) -> Fraction:
    tail = Fraction(1, 1) - sum(p)
    seen_p = Fraction(0, 1)
    acc = Fraction(0, 1)
    for idx in perm:
        acc += w[idx] * (Fraction(1, 1) - seen_p)
        seen_p += p[idx]
    return acc + tail * C


def exact_regret_formula(p: list[Fraction], w: list[Fraction], perm: tuple[int, ...], opt_perm: tuple[int, ...]) -> Fraction:
    pos = {atom: idx for idx, atom in enumerate(perm)}
    m = len(opt_perm)
    reg = Fraction(0, 1)
    for t1 in range(m):
        for t2 in range(t1 + 1, m):
            a, b = opt_perm[t1], opt_perm[t2]
            if pos[b] < pos[a]:
                reg += p[a] * w[b] - p[b] * w[a]
    return reg


def adaptive_dp_min_work(p: list[Fraction], w: list[Fraction], C: Fraction) -> Fraction:
    """Exact optimal adaptive decision-tree expected work over all 2^m checked subsets (allowing early fallback)."""
    m = len(p)
    memo: dict[int, Fraction] = {}

    def solve(mask: int) -> Fraction:
        if mask in memo:
            return memo[mask]
        rem_mass = Fraction(1, 1) - sum(p[i] for i in range(m) if (mask >> i) & 1)
        best = rem_mass * C  # immediate fallback
        for i in range(m):
            if not ((mask >> i) & 1):
                cand = rem_mass * w[i] + solve(mask | (1 << i))
                if cand < best:
                    best = cand
        memo[mask] = best
        return best

    return solve(0)


def main() -> None:
    t0 = time.perf_counter()

    # 1. Exact m=3 disjoint-atom benchmark from T-2409 review (must be 31/10 = 3.10)
    p_bench = [Fraction(3, 10)] * 3
    w_bench = [Fraction(1, 1)] * 3
    w_pref = weighted_expected_work(p_bench, w_bench, (0, 1, 2), Fraction(10, 1))
    w_surv = survival_expected_work(p_bench, w_bench, (0, 1, 2), Fraction(10, 1))
    assert w_pref == Fraction(31, 10)
    assert w_surv == Fraction(31, 10)

    # 2. Brute-force all m! permutations across non-uniform cost instances (m = 2, 3, 4, 5)
    instances = [
        ([Fraction(2, 5), Fraction(1, 5)], [Fraction(50, 1), Fraction(10, 1)], Fraction(500, 1)),
        ([Fraction(3, 10), Fraction(2, 10), Fraction(1, 10)], [Fraction(60, 1), Fraction(15, 1), Fraction(5, 1)], Fraction(800, 1)),
        ([Fraction(6, 25), Fraction(4, 25), Fraction(3, 25), Fraction(2, 25)], [Fraction(80, 1), Fraction(30, 1), Fraction(12, 1), Fraction(6, 1)], Fraction(1000, 1)),
        ([Fraction(5, 25), Fraction(4, 25), Fraction(3, 25), Fraction(2, 25), Fraction(1, 25)], [Fraction(100, 1), Fraction(45, 1), Fraction(20, 1), Fraction(9, 1), Fraction(3, 1)], Fraction(1500, 1)),
    ]
    total_perms_checked = 0
    total_swaps_checked = 0
    dp_matches_full = 0
    for p, w, C in instances:
        m = len(p)
        opt_perm = tuple(sorted(range(m), key=lambda i: (-p[i] / w[i], i)))
        w_opt = weighted_expected_work(p, w, opt_perm, C)
        for perm in itertools.permutations(range(m)):
            wp = weighted_expected_work(p, w, perm, C)
            ws = survival_expected_work(p, w, perm, C)
            assert wp == ws
            reg = exact_regret_formula(p, w, perm, opt_perm)
            assert wp - w_opt == reg
            assert reg >= 0
            total_perms_checked += 1
            # Adjacent swaps
            for k in range(m - 1):
                sw = list(perm)
                sw[k], sw[k + 1] = sw[k + 1], sw[k]
                diff = weighted_expected_work(p, w, tuple(sw), C) - wp
                assert diff == p[perm[k]] * w[perm[k + 1]] - p[perm[k + 1]] * w[perm[k]]
                total_swaps_checked += 1
        # Check adaptive DP agrees with opt_perm when C is large (checking all atoms beats early abort)
        dp_val = adaptive_dp_min_work(p, w, C)
        tail = Fraction(1, 1) - sum(p)
        assert dp_val >= tail * C
        assert dp_val == w_opt
        dp_matches_full += 1

    # Early-abort adaptive DP check (small C where expensive low-mass atom is skipped, still >= tail * C)
    p_ea = [Fraction(1, 5), Fraction(1, 20)]
    w_ea = [Fraction(2, 1), Fraction(50, 1)]
    C_ea = Fraction(100, 1)
    dp_ea = adaptive_dp_min_work(p_ea, w_ea, C_ea)
    full_ea = weighted_expected_work(p_ea, w_ea, (0, 1), C_ea)
    assert dp_ea < full_ea
    assert dp_ea >= (Fraction(1, 1) - sum(p_ea)) * C_ea

    # 3. Unit-cost T-2394 specialization check (m = 4, all 24 permutations)
    p_u = [Fraction(6, 25), Fraction(4, 25), Fraction(3, 25), Fraction(2, 25)]
    w_u = [Fraction(1, 1)] * 4
    C_u = Fraction(500, 1)
    unit_ok = 0
    for perm in itertools.permutations(range(4)):
        wp = weighted_expected_work(p_u, w_u, perm, C_u)
        t2394 = sum((t + 1) * p_u[perm[t]] for t in range(4)) + (Fraction(1, 1) - sum(p_u)) * (4 + C_u)
        assert wp == t2394
        assert wp >= weighted_expected_work(p_u, w_u, (0, 1, 2, 3), C_u)
        unit_ok += 1

    # 4. Residual Shoup sqrt((r - m)/2) <= T + 2 & expected-query cutoff checks
    shoup_checks = 0
    for r, m in [(1009, 4), (65521, 8), (1048583, 16)]:
        rm = r - m
        # Find minimal T with (1 + C(T+2, 2)) / (r - m) >= 1/2
        T = 0
        while Fraction(1 + math.comb(T + 2, 2), rm) < Fraction(1, 2):
            T += 1
        assert math.sqrt(0.5 * rm) <= T + 2
        # Largest q with 2*(1 + C(q+2, 2)) <= r - m gives E[Q | Res] >= (q + 1) / 2
        q = T - 1
        assert 2 * (1 + math.comb(q + 2, 2)) <= rm
        assert (q + 1) / 2 >= 0.4 * math.sqrt(rm)
        shoup_checks += 1

    elapsed = round(time.perf_counter() - t0, 3)
    report = {
        "benchmark_m3_exact": str(w_pref),
        "total_perms_checked": total_perms_checked,
        "total_swaps_checked": total_swaps_checked,
        "dp_matches_full_opt": dp_matches_full,
        "early_abort_strict_and_tail_floor_ok": True,
        "unit_cost_t2394_perms_ok": unit_ok,
        "residual_shoup_checks_ok": shoup_checks,
        "all_checks_passed": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
