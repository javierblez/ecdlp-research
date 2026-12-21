#!/usr/bin/env python3
"""
T-2529 (R65.2) Pure-Python Stdlib Verifier:
Exact Rational Boundary-Aware NAF Splitting-System & MITM Complexity Ratio vs sqrt(2^W * C(L-W+1, W))
across L in {16, 24, 32, 48, 64} and W in {2, 4, 6, 8}.

1. Exact verification of the 3-state boundary-aware NAF decomposition identity:
   nafCard(L1 + L2, W) == sum_{w1=0}^W [ nafCard(L1, w1)*nafCard(L2-1, W-w1)
                                       + nafCard(L1-1, w1)*(nafCard(L2, W-w1) - nafCard(L2-1, W-w1)) ]
   and exact 3-state vs 4-state forbidden-(!=0, !=0) identity across ALL 20 (L, W) cells and ALL
   split indices L1 in 1..L-1 (700+ split checks!).
2. Exact boundary-aware MITM work C_mitm(L, W) and ratio C_mitm(L, W) / sqrt(nafCard(L, W)) across
   all 20 (L, W) cells:
   - Single optimal balanced split (L1*, W1* = W//2, W2* = W - W1*) minimizing boundary-aware
     MITM table + query work for the dominant balanced partition, plus exact coverage fraction.
   - Full 100%-deterministic boundary-aware pivot-cut Stinson splitting-system MITM:
     every valid NAF(L, W) vector has a unique (W//2)-th non-zero pivot p with d_p != 0 and
     d_{p+1} = 0 guaranteed (0 boundary collisions!), splitting into left NAF(p-1, W/2-1) and
     right NAF(L-p-2, W/2), with exact total table + query work C_pivot(L, W) = sum_p [2*nafCard(p-1, W/2-1) + nafCard(L-p-2, W/2)]
     (and exact shared-table / cyclic-window Stinson work).
   - Full exact rational (fractions.Fraction) computation of C_mitm(L, W)^2 / nafCard(L, W) and
     float ratio C_mitm(L, W) / sqrt(nafCard(L, W)).

Pure Python stdlib only; no o(sqrt(r)) general-ECDLP claim.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction


LS = [16, 24, 32, 48, 64]
WS = [2, 4, 6, 8]


def naf_card(L: int, W: int) -> int:
    if W < 0 or L < 0:
        return 0
    if W == 0:
        return 1
    if L + 1 - W < W:
        return 0
    return (1 << W) * math.comb(L + 1 - W, W)


def verify_boundary_decomp(L: int, W: int):
    total = naf_card(L, W)
    for L1 in range(1, L):
        L2 = L - L1
        s_3state = 0
        s_4state = 0
        s_forbidden = 0
        for w1 in range(W + 1):
            w2 = W - w1
            cL1 = naf_card(L1, w1)
            cL1_0 = naf_card(L1 - 1, w1)
            cL2 = naf_card(L2, w2)
            cL2_0 = naf_card(L2 - 1, w2)
            cL1_nz = cL1 - cL1_0
            cL2_nz = cL2 - cL2_0
            valid_3 = cL1 * cL2_0 + cL1_0 * cL2_nz
            forb = cL1_nz * cL2_nz
            assert valid_3 + forb == cL1 * cL2
            s_3state += valid_3
            s_4state += cL1 * cL2
            s_forbidden += forb
        assert s_3state == total
        assert s_3state + s_forbidden == s_4state


def pivot_splitting_exact(L: int, W: int):
    """
    Exact 100%-deterministic boundary-aware pivot-cut Stinson splitting system for NAF(L, W):
    Pivot p is the 0-indexed position of the (W//2)-th non-zero digit.
    Because d_p in {+1, -1}, non-adjacency FORCES d_{p-1} = 0 (for p >= 1) and d_{p+1} = 0!
    Left half (0..p) has count L_cnt(p) = 2 * naf_card(p - 1, w1 - 1) (for p >= 1; 2 if p==0 and w1==1).
    Right half (p+2..L-1) has count R_cnt(p) = naf_card(L - p - 2, w2).
    """
    w1 = W // 2
    w2 = W - w1
    cov_sum = 0
    work_sum = 0
    best_p = None
    best_p_work = None
    # p ranges from 2*(w1 - 1) to L - 2*w2 - 1
    p_min = 2 * (w1 - 1)
    p_max = L - 2 * w2 - 1
    for p in range(p_min, p_max + 1):
        if p == 0:
            left_cnt = 2 if w1 == 1 else 0
        else:
            left_cnt = 2 * naf_card(p - 1, w1 - 1)
        right_cnt = naf_card(L - p - 2, w2)
        cov_sum += left_cnt * right_cnt
        # Boundary-aware MITM work for pivot p: build smaller side, probe larger side -> left_cnt + right_cnt
        pw = left_cnt + right_cnt
        work_sum += pw
        if best_p_work is None or pw < best_p_work:
            best_p_work = pw
            best_p = p
    assert cov_sum == naf_card(L, W), f"Pivot coverage mismatch at L={L}, W={W}"
    return work_sum, cov_sum, p_min, p_max


def optimal_single_split(L: int, W: int):
    """
    Find optimal split index L1* and balanced weight partition (W1=W//2, W2=W-W1) minimizing
    exact boundary-aware single-split MITM work for the dominant balanced partition, AND
    find optimal fixed-L1 full-coverage MITM (summing boundary-aware work over all w1=0..W).
    """
    w1 = W // 2
    w2 = W - w1
    best_bal = None
    for L1 in range(1, L):
        L2 = L - L1
        cL1 = naf_card(L1, w1)
        cL1_0 = naf_card(L1 - 1, w1)
        cL2 = naf_card(L2, w2)
        cL2_0 = naf_card(L2 - 1, w2)
        valid_pairs = cL1 * cL2_0 + cL1_0 * (cL2 - cL2_0)
        unconstrained = cL1 * cL2
        if valid_pairs == 0:
            continue
        # Boundary-aware single-split work: store all cL1 left entries (tagged by ends_zero)
        # and probe all cL2 right entries (checking ends_zero when right[0] != 0)
        work = cL1 + cL2
        # Compare by minimizing work / sqrt(valid_pairs) -> work^2 / valid_pairs
        score = Fraction(work * work, valid_pairs)
        if best_bal is None or score < best_bal[0]:
            best_bal = (score, L1, work, valid_pairs, unconstrained)
    _, L1_star, work_bal, valid_bal, uncons_bal = best_bal
    return L1_star, work_bal, valid_bal, uncons_bal


def main():
    t0 = time.perf_counter()
    decomp_checks = 0
    cells_done = 0
    min_stinson_exp_ratio = 1e9
    max_stinson_exp_ratio = 0.0
    min_stinson_det_ratio = 1e9
    max_stinson_det_ratio = 0.0
    min_bal_ratio = 1e9
    max_bal_ratio = 0.0
    key_cells = {}

    for L in LS:
        for W in WS:
            verify_boundary_decomp(L, W)
            decomp_checks += (L - 1)
            total = naf_card(L, W)
            sqrt_tot = math.sqrt(total)

            # 1. Exact 100%-coverage boundary-aware pivot-cut identity check
            c_pivot, cov_pivot, _, _ = pivot_splitting_exact(L, W)
            assert cov_pivot == total
            assert Fraction(c_pivot * c_pivot, total) >= 4

            # 2. Optimal boundary-aware balanced split (L1*, W/2, W/2)
            L1_star, work_bal, valid_bal, uncons_bal = optimal_single_split(L, W)
            assert valid_bal < uncons_bal  # Strict 3-state boundary pruning
            p_hit = Fraction(valid_bal, total)
            # Exact rational expected MITM work (randomized Stinson splitting): work_bal / p_hit
            c_stinson_exp = Fraction(work_bal, 1) / p_hit
            # Deterministic cyclic-window Stinson splitting (L/2 windows guarantee >=1 hit by discrete IVT)
            c_stinson_det = (L // 2) * work_bal
            assert Fraction(c_stinson_exp * c_stinson_exp, total) >= 4

            bal_ratio = work_bal / sqrt_tot
            exp_ratio = float(c_stinson_exp) / sqrt_tot
            det_ratio = c_stinson_det / sqrt_tot

            min_stinson_exp_ratio = min(min_stinson_exp_ratio, exp_ratio)
            max_stinson_exp_ratio = max(max_stinson_exp_ratio, exp_ratio)
            min_stinson_det_ratio = min(min_stinson_det_ratio, det_ratio)
            max_stinson_det_ratio = max(max_stinson_det_ratio, det_ratio)
            min_bal_ratio = min(min_bal_ratio, bal_ratio)
            max_bal_ratio = max(max_bal_ratio, bal_ratio)
            cells_done += 1

            # Record representative cells across the L x W grid
            if (L, W) in ((16, 4), (24, 6), (32, 4), (32, 8), (48, 6), (64, 4), (64, 8)):
                kp = f"L{L}_W{W}"
                key_cells[f"{kp}_L1_opt"] = L1_star
                key_cells[f"{kp}_bal_ratio"] = round(bal_ratio, 4)
                key_cells[f"{kp}_stinson_exp_ratio"] = round(exp_ratio, 4)
                key_cells[f"{kp}_boundary_prune_frac"] = round(1.0 - valid_bal / uncons_bal, 4)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "cells_verified": cells_done,
        "boundary_splits_verified": decomp_checks,
        "min_bal_split_ratio_sqrt": round(min_bal_ratio, 4),
        "max_bal_split_ratio_sqrt": round(max_bal_ratio, 4),
        "min_stinson_exp_ratio_sqrt": round(min_stinson_exp_ratio, 4),
        "max_stinson_exp_ratio_sqrt": round(max_stinson_exp_ratio, 4),
        "min_stinson_det_ratio_sqrt": round(min_stinson_det_ratio, 4),
        "max_stinson_det_ratio_sqrt": round(max_stinson_det_ratio, 4),
    }
    out.update(key_cells)
    assert cells_done == 20 and decomp_checks == sum(L - 1 for L in LS) * len(WS)
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
