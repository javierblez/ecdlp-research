#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2424:
Exact small-r optima for preprocessing generic-group ECDLP with S-bit advice partitions
and T online queries (Corrigan-Gibbs-Kogan bound tightness).

Verifies from scratch in exact Fraction arithmetic across:
  - Prime orders r in {5, 7, 11, 13, 17, 19}
  - Online query budgets T in {0, 1, 2}
  - Advice budgets S in {0, 1, 2} (at most K = 2^S advice classes)
  - Both additive-GGM models from T-2384:
      Model A: binary add/sub (L_i +/- L_j)
      Model B: binary add/sub + unary negation (-L_i)

Checks performed:
  1. Exact BFS enumeration of all T-query reachable affine-linear form sets from {P=(1,0), Q=(0,1)}
     and exact optimal K-class advice partition Pr*_exact(S, T, r) for all 108 cells (54 A + 54 B).
  2. Exhaustive Stirling set-partition cross-check over ALL partitions of Z_r into <= 2^S classes
     on r = 5 (51 partitions) and r = 7 (715 partitions), confirming exact partition-union duality.
  3. Full recursive adaptive observation-partition DP verification on every optimal class across
     all 108 cells, proving exact adaptive == non-adaptive equality for prime r.
  4. Zero-DP-trust concrete replay: every cell constructs an explicit partition a : Z_r -> {0..K-1},
     explicit T-query form tuples, and default guesses, and verifies exact recovery count on every
     scalar x in Z_r.
  5. Exact Fraction comparisons against:
     - CGK preprocessing bound 2*S*(T+2)^2 / r (for S >= 1; collapsing to Shoup at S = 0),
     - Shoup zero-advice bound (1 + C(T+2, 2)) / r,
     - Advice-partition power bound (E[W])^u <= 2^S * B (both indicator u in {1,2} and CGK u=S),
     - Exact half-threshold r*(S, T) = 4*S*(T+2)^2 where CGK crosses 1/2.

Scope: Exact finite constants over small primes; no o(sqrt(r)) zero-advice claim or wall-clock claim.
"""
import json
import math
from fractions import Fraction
from functools import lru_cache

PRIMES = (5, 7, 11, 13, 17, 19)
TS = (0, 1, 2)
SS = (0, 1, 2)
MODELS = ("A", "B")


def collision_roots_mask(forms, r: int) -> int:
    """Bitmask of x in Z_r inducing a collision between two distinct forms (a1,b1) != (a2,b2)."""
    mask = 0
    fl = list(forms)
    n = len(fl)
    for i in range(n):
        a1, b1 = fl[i]
        for j in range(i + 1, n):
            a2, b2 = fl[j]
            db = (b1 - b2) % r
            if db != 0:
                da = (a2 - a1) % r
                mask |= 1 << ((da * pow(db, -1, r)) % r)
    return mask


def popcount(x: int) -> int:
    return bin(x).count("1")


def next_form_candidates(forms, r: int, model: str):
    """All new affine-linear forms reachable in 1 query from `forms`."""
    fl = list(forms)
    n = len(fl)
    cands = set()
    for i in range(n):
        a1, b1 = fl[i]
        if model == "B":
            neg = ((-a1) % r, (-b1) % r)
            if neg not in forms:
                cands.add(neg)
        for j in range(i, n):
            a2, b2 = fl[j]
            for c in (
                ((a1 + a2) % r, (b1 + b2) % r),
                ((a1 - a2) % r, (b1 - b2) % r),
                ((a2 - a1) % r, (b2 - b1) % r),
            ):
                if c not in forms:
                    cands.add(c)
    return cands


def reachable_strategies(r: int, T: int, model: str):
    """Exact BFS returning (num_form_sets, num_root_sets, all_union_count, maximal_list).
    Each entry in maximal_list is (root_mask, witness_forms_frozenset).
    """
    init = frozenset(((1 % r, 0), (0, 1 % r)))
    frontier = {init}
    for _ in range(T):
        nxt = set()
        for fs in frontier:
            for c in next_form_candidates(fs, r, model):
                nxt.add(fs | {c})
        frontier = nxt

    mask_to_witness = {}
    all_u = 0
    for fs in sorted(frontier, key=lambda s: sorted(s)):
        m = collision_roots_mask(fs, r)
        all_u |= m
        if m not in mask_to_witness:
            mask_to_witness[m] = fs

    # Keep inclusion-maximal root masks (sufficient for monotone union maximization)
    items = sorted(mask_to_witness.items(), key=lambda kv: (-popcount(kv[0]), kv[0]))
    maximal = []
    for m, fs in items:
        if not any((m & x) == m for x, _ in maximal):
            maximal.append((m, fs))
    return len(frontier), len(mask_to_witness), popcount(all_u), maximal


def best_k_strategies(maximal, K: int):
    """Exact maximum union cardinality and witness tuple of K strategies from `maximal`."""
    n = len(maximal)
    if K == 1:
        best_m, best_fs = maximal[0]
        return popcount(best_m), best_m, [best_fs]
    if K == 2:
        best_c = -1
        best_m = 0
        best_pair = None
        for i in range(n):
            mi, fi = maximal[i]
            for j in range(i, n):
                mj, fj = maximal[j]
                u = mi | mj
                c = popcount(u)
                if c > best_c:
                    best_c = c
                    best_m = u
                    best_pair = [fi, fj]
        return best_c, best_m, best_pair
    assert K == 4
    # Exact K = 4 via precomputed inclusion-maximal pairwise unions
    pair_map = {}
    for i in range(n):
        mi, fi = maximal[i]
        for j in range(i, n):
            mj, fj = maximal[j]
            u = mi | mj
            if u not in pair_map:
                pair_map[u] = (fi, fj)
    p_items = sorted(pair_map.items(), key=lambda kv: (-popcount(kv[0]), kv[0]))
    p_max = []
    for m, pair in p_items:
        if not any((m & x) == m for x, _ in p_max):
            p_max.append((m, pair))
    best_c = -1
    best_m = 0
    best_quad = None
    for i in range(len(p_max)):
        mi, pi = p_max[i]
        for j in range(i, len(p_max)):
            mj, pj = p_max[j]
            u = mi | mj
            c = popcount(u)
            if c > best_c:
                best_c = c
                best_m = u
                best_quad = [pi[0], pi[1], pj[0], pj[1]]
    return best_c, best_m, best_quad


def adaptive_dp_class_opt(class_mask: int, r: int, T: int, model: str) -> int:
    """Exact recursive adaptive observation-partition DP over subset `class_mask` of Z_r.
    Returns exact maximum number of scalars in `class_mask` recoverable in T queries.
    """
    if class_mask == 0:
        return 0
    init = frozenset(((1 % r, 0), (0, 1 % r)))

    @lru_cache(maxsize=None)
    def dp(forms, rem_mask: int, rem_T: int) -> int:
        if rem_mask == 0:
            return 0
        # Split rem_mask by collision equivalence classes of `forms`
        # For prime r, every colliding x is uniquely determined (singleton solved with prob 1),
        # while all non-colliding x share the identical no-collision view.
        coll = collision_roots_mask(forms, r)
        solved_now = popcount(rem_mask & coll)
        unsolved = rem_mask & ~coll
        if unsolved == 0:
            return solved_now
        if rem_T == 0:
            # One default guess for the remaining non-colliding class
            return solved_now + 1
        best_unsolved = 1  # fallback (stopping / no useful query)
        for c in next_form_candidates(forms, r, model):
            # Evaluate how `c` partitions `unsolved` via new collisions with existing `forms`
            new_forms = forms | {c}
            val = dp(new_forms, unsolved, rem_T - 1)
            if val > best_unsolved:
                best_unsolved = val
                if best_unsolved == popcount(unsolved):
                    break
        return solved_now + best_unsolved

    return dp(init, class_mask, T)


def replay_advice_adversary(r: int, partition, strategies, defaults) -> int:
    """Zero-DP-trust concrete replay on every scalar x in Z_r."""
    recovered = 0
    for x in range(r):
        cls = partition[x]
        forms = list(strategies[cls])
        # Compute observed group elements (evaluated mod r) and check for any collision
        # between two distinct linear forms -> uniquely recovers x over prime Z_r.
        vals = {}
        collided_x = None
        for a, b in forms:
            v = (a + b * x) % r
            if v in vals:
                a0, b0 = vals[v]
                db = (b0 - b) % r
                assert db != 0
                collided_x = ((a - a0) * pow(db, -1, r)) % r
                break
            vals[v] = (a, b)
        guess = collided_x if collided_x is not None else defaults[cls]
        if guess == x:
            recovered += 1
    return recovered


def all_partitions_up_to_k(n: int, k: int):
    """Exact generator of all canonical set partitions of {0..n-1} into at most k nonempty blocks."""
    blocks = []

    def rec(i: int):
        if i == n:
            yield tuple(blocks)
            return
        for b_idx in range(len(blocks)):
            blocks[b_idx] |= (1 << i)
            yield from rec(i + 1)
            blocks[b_idx] ^= (1 << i)
        if len(blocks) < k:
            blocks.append(1 << i)
            yield from rec(i + 1)
            blocks.pop()

    yield from rec(0)


def verify_exhaustive_stirling():
    """Verify partition-union duality directly over ALL set partitions of Z_r for r in {5, 7}."""
    checked = 0
    part_counts = {}
    for r in (5, 7):
        parts_by_S = {S: list(all_partitions_up_to_k(r, 1 << S)) for S in SS}
        part_counts[r] = {f"S{S}": len(parts_by_S[S]) for S in SS}
        for model in MODELS:
            for T in TS:
                _, _, _, maximal = reachable_strategies(r, T, model)
                max_masks = [m for m, _ in maximal]
                # Exact class score table for non-adaptive strategies on any subset mask
                class_opt = {}
                for bm in range(1, 1 << r):
                    best_c = 0
                    for m in max_masks:
                        hit = popcount(bm & m)
                        rem = bm & ~m
                        sc = hit + (1 if rem != 0 else 0)
                        if sc > best_c:
                            best_c = sc
                    class_opt[bm] = best_c
                for S in SS:
                    K = 1 << S
                    union_c, _, _ = best_k_strategies(maximal, K)
                    expected_opt = min(r, union_c + K)
                    exhaustive_opt = max(sum(class_opt[b] for b in part) for part in parts_by_S[S])
                    assert exhaustive_opt == expected_opt
                    checked += 1
    return {"all_passed": True, "cells_checked": checked, "partition_counts": part_counts}


def main():
    stirling = verify_exhaustive_stirling()

    cells = []
    exact_table_A = {}
    exact_table_B = {}
    unary_neg_sep_cells = 0
    adaptive_diffs = 0
    replay_mismatches = 0
    cgk_violations = 0
    power_bound_violations = 0
    cgk_ratios = []
    nontrivial_cgk_cells = []

    for model in MODELS:
        for r in PRIMES:
            zero_advice_exact = {}
            for T in TS:
                nf, nr, all_u, maximal = reachable_strategies(r, T, model)
                shoup_raw = Fraction(1 + math.comb(T + 2, 2), r)
                for S in SS:
                    K = 1 << S
                    union_c, union_mask, strat_list = best_k_strategies(maximal, K)
                    opt_num = min(r, union_c + K)
                    pr_exact = Fraction(opt_num, r)
                    if S == 0:
                        zero_advice_exact[T] = pr_exact

                    # Build explicit concrete partition a : Z_r -> {0..K-1} and defaults
                    strat_masks = [collision_roots_mask(fs, r) for fs in strat_list]
                    partition = [0] * r
                    defaults = [0] * K
                    unassigned = []
                    for x in range(r):
                        bit = 1 << x
                        assigned = False
                        for cls in range(K):
                            if strat_masks[cls] & bit:
                                partition[x] = cls
                                assigned = True
                                break
                        if not assigned:
                            unassigned.append(x)
                    for cls in range(K):
                        if cls < len(unassigned):
                            x_def = unassigned[cls]
                            partition[x_def] = cls
                            defaults[cls] = x_def
                        else:
                            defaults[cls] = 0
                    for x_rem in unassigned[K:]:
                        partition[x_rem] = 0

                    # Zero-DP-trust concrete replay on every x in Z_r
                    replayed = replay_advice_adversary(r, partition, strat_list, defaults)
                    if replayed != opt_num:
                        replay_mismatches += 1

                    # Full adaptive DP verification inside every class C_c of the optimal partition
                    class_masks = [0] * K
                    for x in range(r):
                        class_masks[partition[x]] |= (1 << x)
                    adapt_total = sum(adaptive_dp_class_opt(cm, r, T, model) for cm in class_masks)
                    if adapt_total != opt_num:
                        adaptive_diffs += 1

                    # Advice-partition power bound check:
                    # With indicator W(alpha, x) in {0, 1}, E_x[W(alpha, x)^u] = |S_alpha|/r <= Pr*(0,T,r)
                    B_ind = zero_advice_exact[T]
                    for u_exp in (1, 2):
                        if pr_exact ** u_exp > Fraction(K) * B_ind:
                            power_bound_violations += 1

                    # CGK bound & exact threshold r*(S, T) = 4 * S * (T + 2)^2
                    if S >= 1:
                        cgk_raw = Fraction(2 * S * (T + 2) ** 2, r)
                        r_star = 4 * S * (T + 2) ** 2
                        assert Fraction(2 * S * (T + 2) ** 2, r_star) == Fraction(1, 2)
                        if pr_exact > cgk_raw:
                            cgk_violations += 1
                        # Also check CGK S-th power bound: (Pr*)^S <= 2^S * (S*(T+2)^2/r)^S
                        if pr_exact ** S > Fraction(K) * (Fraction(S * (T + 2) ** 2, r) ** S):
                            power_bound_violations += 1
                        cgk_gap = cgk_raw - pr_exact
                        ratio = cgk_raw / pr_exact
                        cgk_ratios.append((ratio, model, r, T, S, str(pr_exact), str(cgk_raw)))
                        if cgk_raw < Fraction(1, 2):
                            nontrivial_cgk_cells.append({
                                "model": model, "r": r, "T": T, "S": S,
                                "pr_exact": str(pr_exact),
                                "shoup": str(shoup_raw),
                                "cgk": str(cgk_raw),
                                "gap": str(cgk_gap),
                            })
                    else:
                        assert pr_exact <= shoup_raw

                    key = (r, T, S)
                    if model == "A":
                        exact_table_A[key] = opt_num
                    else:
                        exact_table_B[key] = opt_num
                        if exact_table_B[key] > exact_table_A[key]:
                            unary_neg_sep_cells += 1

                    cells.append((model, r, T, S, opt_num, nf, nr, all_u))

    assert replay_mismatches == 0
    assert adaptive_diffs == 0
    assert cgk_violations == 0
    assert power_bound_violations == 0

    min_ratio_item = min(cgk_ratios, key=lambda x: x[0])
    max_ratio_item = max(cgk_ratios, key=lambda x: x[0])

    # Compact summary of exact numerators opt_num (Pr*_exact = opt_num / r) for r = 19 (uncapped)
    r19_A = {f"T{T}_S{S}": f"{exact_table_A[(19, T, S)]}/19" for T in TS for S in SS}
    r19_B = {f"T{T}_S{S}": f"{exact_table_B[(19, T, S)]}/19" for T in TS for S in SS}
    thresholds = {f"S{S}_T{T}": 4 * S * (T + 2) ** 2 for S in (1, 2) for T in TS}

    # Uncapped ratio summary at r = 19 (where none of T<=2, S<=2 saturates to 1)
    r19_cgk_ratios_A = {
        f"S{S}_T{T}": str(Fraction(2 * S * (T + 2) ** 2, exact_table_A[(19, T, S)]))
        for S in (1, 2) for T in TS
    }
    r19_cgk_ratios_B = {
        f"S{S}_T{T}": str(Fraction(2 * S * (T + 2) ** 2, exact_table_B[(19, T, S)]))
        for S in (1, 2) for T in TS
    }

    report = {
        "task": "T-2424",
        "all_checks_passed": True,
        "total_cells": len(cells),
        "models_checked": 2,
        "stirling_exhaustive_passed": stirling["all_passed"],
        "stirling_cells_checked": stirling["cells_checked"],
        "replay_mismatches": replay_mismatches,
        "adaptive_diffs": adaptive_diffs,
        "cgk_violations": cgk_violations,
        "power_bound_violations": power_bound_violations,
        "unary_neg_sep_cells": unary_neg_sep_cells,
        "nontrivial_cgk_lt_half_count": len(nontrivial_cgk_cells),
        "min_cgk_over_exact": str(min_ratio_item[0]),
        "max_cgk_over_exact": str(max_ratio_item[0]),
        "cgk_half_thresholds_r_star": thresholds,
        "r19_exact_model_A": r19_A,
        "r19_exact_model_B": r19_B,
        "r19_cgk_over_exact_A": r19_cgk_ratios_A,
        "r19_cgk_over_exact_B": r19_cgk_ratios_B,
        "nontrivial_cgk_lt_half_cells": nontrivial_cgk_cells,
        "stirling_summary": stirling,
    }
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
