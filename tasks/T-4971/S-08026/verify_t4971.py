#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-4971 (< 5 s runtime).

1. Regenerates the 1200 uniform random baseline m-sets (300 per cell, T-3592 seed rule)
   across the four out-of-sample cells: (4093, 6), (16363, 6), (4093, 24), (65521, 12).
2. Recomputes exact half-spectrum maxima M(S)^2 from scratch for all 1280 sets (1200 baseline
   + 80 search runs from runs_t4971.jsonl) using Rader's prime-root ordering of (Z/rZ)^*,
   cross-checked against direct summation over k = 1..(r-1)/2 to machine precision (<1e-12).
3. Refits both linear models by ordinary least squares on the ten published cells from
   T-3592 (S-05338) and T-4621 (S-05693):
     Form 1 (single-variable): rho ~ 1 + (log r)/m
     Form 2 (two-variable):    rho ~ 1 + log r + log m
4. Reports the four measured search-to-random ratios, predicted values and absolute errors
   of both forms, sensitivity to baseline median convention, and the pre-registered verdict.
   Makes no sub-sqrt(r) ECDLP complexity claim.
"""
from itertools import repeat
import json
import math
import operator
import random
import time

TEN_PUBLISHED_CELLS = [
    (4093, 8, 0.7924),
    (4093, 12, 0.7031),
    (4093, 16, 0.6598),
    (8209, 8, 0.8227),
    (8209, 16, 0.6846),
    (16363, 8, 0.8579),
    (16363, 9, 0.8246),
    (16363, 14, 0.7395),
    (16363, 16, 0.7271),
    (16363, 19, 0.6935),
]

TEST_CELLS = [
    (4093, 6),
    (16363, 6),
    (4093, 24),
    (65521, 12),
]

RUNS_PER_CELL = 20
BASELINE_PER_CELL = 300
BUDGET = 20000


def primitive_root(p):
    """Smallest primitive root modulo prime p."""
    n = p - 1
    facs = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0:
                t //= d
        d += 1
    if t > 1:
        facs.append(t)
    for g in range(2, p):
        if all(pow(g, n // q, p) != 1 for q in facs):
            return g
    raise ValueError(f"No primitive root found for {p}")


class RaderHalfSpectrum:
    """Exact half-spectrum M(S)^2 evaluator over prime modulus r using pure Python stdlib.

    Since g has multiplicative order r - 1 = 2 * half mod r and g^half == -1 (mod r),
    {g^u mod r : 0 <= u < half} hits exactly one representative of every conjugate pair
    {k, r - k} (1 <= k <= half). Thus max_{1 <= k <= half} |sum_{a in S} w^{k a}|^2 equals
    max_{0 <= u < half} |sum_{a in S} w^{g^{u + log_g(a)}}|^2, turning each element's
    frequency vector into a contiguous slice of a single precomputed wave array.
    """

    def __init__(self, r):
        self.r = r
        self.half = (r - 1) // 2
        self.g = primitive_root(r)
        self.dlog = [0] * r
        wave = []
        x = 1
        twopi_r = 2.0 * math.pi / r
        for u in range(r - 1):
            self.dlog[x] = u
            wave.append(complex(math.cos(twopi_r * x), math.sin(twopi_r * x)))
            x = (x * self.g) % r
        assert x == 1
        self.wave = wave + wave[: self.half]
        self.tab = [
            complex(math.cos(twopi_r * j), math.sin(twopi_r * j)) for j in range(r)
        ]

    def m2(self, S):
        m = len(S)
        half = self.half
        dlog = self.dlog
        wave = self.wave
        add = operator.add
        it = iter(S)
        a0 = next(it)
        if a0 == 0:
            acc = [1.0 + 0.0j] * half
        else:
            v0 = dlog[a0]
            acc = wave[v0 : v0 + half]
        for a in it:
            if a == 0:
                acc = list(map(add, acc, repeat(1.0 + 0.0j, half)))
            else:
                v = dlog[a]
                acc = list(map(add, acc, wave[v : v + half]))
        mx = max(map(abs, acc))
        return (mx * mx) / (m * m)

    def m2_direct(self, S):
        m = len(S)
        tab = self.tab
        r = self.r
        best = 0.0
        for k in range(1, self.half + 1):
            acc = 0.0j
            for a in S:
                acc += tab[(k * a) % r]
            val = acc.real * acc.real + acc.imag * acc.imag
            if val > best:
                best = val
        return best / (m * m)


def baseline_sets(r, m):
    """Exact T-3592 uniform random m-set generator."""
    return [
        random.Random((r * 1000003 + m) * 7919 + 1000003 + i).sample(range(r), m)
        for i in range(BASELINE_PER_CELL)
    ]


def bootstrap_median_ci(vals, reps=2000, seed=7):
    rng = random.Random(seed)
    n = len(vals)
    meds = sorted(
        sorted(rng.choices(vals, k=n))[n // 2] for _ in range(reps)
    )
    return meds[int(0.025 * reps)], meds[int(0.975 * reps)]


def solve_linear(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: abs(M[i][c]))
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0.0:
                fac = M[i][c]
                M[i] = [v - fac * w for v, w in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def fit_ols(cells, feat_fn):
    X = [[1.0] + feat_fn(r, m) for r, m, _ in cells]
    y = [rho for _, _, rho in cells]
    p = len(X[0])
    A = [[sum(row[i] * row[j] for row in X) for j in range(p)] for i in range(p)]
    b = [sum(row[i] * yy for row, yy in zip(X, y)) for i in range(p)]
    beta = solve_linear(A, b)
    res = [yy - sum(bb * xx for bb, xx in zip(beta, row)) for row, yy in zip(X, y)]
    sd = math.sqrt(sum(e * e for e in res) / (len(y) - p))
    return beta, sd, max(abs(e) for e in res)


def main():
    t0 = time.time()

    # 1. Refit both forms on the 10 published cells
    feat_one = lambda r, m: [math.log(r) / m]
    feat_two = lambda r, m: [math.log(r), math.log(m)]
    beta_one, sd_one, maxres_one = fit_ols(TEN_PUBLISHED_CELLS, feat_one)
    beta_two, sd_two, maxres_two = fit_ols(TEN_PUBLISHED_CELLS, feat_two)

    # Verify refit reproduces published T-4971 coefficients
    assert abs(beta_one[0] - 0.5561) < 5e-4 and abs(beta_one[1] - 0.2417) < 5e-4
    assert (
        abs(beta_two[0] - 0.7898) < 5e-4
        and abs(beta_two[1] - 0.0474) < 5e-4
        and abs(beta_two[2] - (-0.1904)) < 5e-4
    )

    # 2. Load 80 search runs
    with open("runs_t4971.jsonl", "r", encoding="utf-8") as f:
        runs = [json.loads(line) for line in f if line.strip()]
    assert len(runs) == len(TEST_CELLS) * RUNS_PER_CELL

    by_key = {}
    for d in runs:
        key = (d["r"], d["m"], d["run"])
        assert (d["r"], d["m"]) in TEST_CELLS
        assert 0 <= d["run"] < RUNS_PER_CELL
        assert key not in by_key
        by_key[key] = d

    # 3. Build Rader evaluators per prime and self-check against direct DFT
    evaluators = {}
    for r in sorted({r for r, _ in TEST_CELLS}):
        ev = RaderHalfSpectrum(r)
        # Cross-check Rader vs direct DFT on 2 deterministic subsets (including 0)
        sample_s = [0] + random.Random(r + 1337).sample(range(1, r), 7)
        assert abs(ev.m2(sample_s) - ev.m2_direct(sample_s)) < 1e-12
        evaluators[r] = ev

    # 4. Recompute M^2 from scratch for all 1200 baseline sets + 80 search sets
    spectra_recomputed = 0
    cells_out = {}
    cells_pass_supports = 0
    cells_two_var_gt_004 = 0
    cells_two_var_le_002 = 0
    cells_one_var_gt_002 = 0

    for r, m in TEST_CELLS:
        ev = evaluators[r]
        b_sets = baseline_sets(r, m)
        base_vals = sorted(ev.m2(S) for S in b_sets)
        spectra_recomputed += BASELINE_PER_CELL

        # T-3592 / T-4621 upper-median convention (index 150) + conventional midpoint check
        rand_med = base_vals[BASELINE_PER_CELL // 2]
        rand_med_conv = 0.5 * (
            base_vals[BASELINE_PER_CELL // 2 - 1] + base_vals[BASELINE_PER_CELL // 2]
        )
        ci_lo, ci_hi = bootstrap_median_ci(base_vals)

        search_vals = []
        for idx in range(RUNS_PER_CELL):
            d = by_key[(r, m, idx)]
            S = d["best_set"]
            assert len(S) == m and len(set(S)) == m and all(0 <= x < r for x in S)
            assert d["evaluations"] == BUDGET
            v = ev.m2(S)
            if idx == 0:
                # Extra direct-DFT cross-check on run 0 of every cell
                assert abs(v - ev.m2_direct(S)) < 1e-12
            assert abs(v - d["M2"]) < 1e-9 and abs(v - d["M2_search"]) < 1e-9, (
                r,
                m,
                idx,
                v,
                d["M2"],
            )
            search_vals.append(v)
            spectra_recomputed += 1

        search_vals.sort()
        search_med = 0.5 * (
            search_vals[RUNS_PER_CELL // 2 - 1] + search_vals[RUNS_PER_CELL // 2]
        )
        floor = (r - m) / (m * (r - 1))
        assert search_vals[0] > floor

        ratio = search_med / rand_med
        ratio_conv = search_med / rand_med_conv

        pred_one = beta_one[0] + beta_one[1] * (math.log(r) / m)
        pred_two = (
            beta_two[0] + beta_two[1] * math.log(r) + beta_two[2] * math.log(m)
        )

        err_one = abs(pred_one - ratio)
        err_two = abs(pred_two - ratio)

        if err_two <= 0.02:
            cells_two_var_le_002 += 1
        if err_one > 0.02:
            cells_one_var_gt_002 += 1
        if err_two <= 0.02 and err_one > 0.02:
            cells_pass_supports += 1
        if err_two > 0.04:
            cells_two_var_gt_004 += 1

        cells_out[f"r{r}_m{m}"] = {
            "r": r,
            "m": m,
            "log_r_over_m": round(math.log(r) / m, 4),
            "random_median_M2": round(rand_med, 6),
            "random_median_ci": [round(ci_lo, 6), round(ci_hi, 6)],
            "search_median_M2": round(search_med, 6),
            "search_min_M2": round(search_vals[0], 6),
            "search_max_M2": round(search_vals[-1], 6),
            "measured_ratio": round(ratio, 4),
            "measured_ratio_conventional_median": round(ratio_conv, 4),
            "pred_log_r_over_m": round(pred_one, 4),
            "pred_two_var": round(pred_two, 4),
            "err_log_r_over_m": round(err_one, 4),
            "err_two_var": round(err_two, 4),
            "parseval_floor": round(floor, 6),
        }

    assert spectra_recomputed == 1280

    if cells_pass_supports >= 3:
        verdict = "supports"
    elif cells_two_var_gt_004 >= 2:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "ok": True,
        "task": "T-4971",
        "no_sub_sqrt_claim": True,
        "runs": len(runs),
        "baseline_sets": len(TEST_CELLS) * BASELINE_PER_CELL,
        "spectra_recomputed": spectra_recomputed,
        "ols_ten_cells": {
            "log_r_over_m_coeffs": [round(b, 4) for b in beta_one],
            "log_r_over_m_resid_sd": round(sd_one, 4),
            "two_var_coeffs": [round(b, 4) for b in beta_two],
            "two_var_resid_sd": round(sd_two, 4),
        },
        "cells_two_var_le_002": cells_two_var_le_002,
        "cells_one_var_gt_002": cells_one_var_gt_002,
        "cells_pass_supports_clause": cells_pass_supports,
        "cells_two_var_gt_004": cells_two_var_gt_004,
        "verdict": verdict,
        "cells": cells_out,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
