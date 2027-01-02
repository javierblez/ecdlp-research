#!/usr/bin/env python3
"""Deterministic verifier for T-11055 (ECDLP.R1031.H2).

The formal proof is the Lean 4 artifact R1031.lean.  This pure-stdlib script
independently checks the arithmetic work-conservation implication
  (r - 1 <= 6*c*W_base^2, 1 <= C_lift, C_lift*W_base <= W_lift)
    => C_lift^2*(r - 1) <= 6*c*W_lift^2
       and r - 1 <= 6*c*W_lift^2
over an exhaustive small parameter grid and deterministic larger samples, and
checks the implied sqrt(6) baseline scaling W_lift >= sqrt((r-1)/(6c)).
"""
import json
import math
import random


def check_case(r, c, C_lift, W_lift):
    """Return True iff the conclusion and no-speedup bound hold."""
    num = r - 1
    return (
        C_lift * C_lift * num <= 6 * c * W_lift * W_lift
        and num <= 6 * c * W_lift * W_lift
        and not (6 * c * W_lift * W_lift < num)
    )


def main():
    rng = random.Random(20270102)
    grid_cases = 0
    grid_ok = 0
    max_r_grid = 300
    max_c_grid = 12
    max_w_grid = 160

    # Exhaustive grid over small natural parameters.
    for r in range(2, max_r_grid + 1):
        num = r - 1
        for c in range(1, max_c_grid + 1):
            for W_base in range(0, max_w_grid + 1):
                if num > 6 * c * W_base * W_base:
                    continue
                for C_lift in (1, 2, 3, 5, 8):
                    for extra in (0, 1, 2, 7, 41):
                        W_lift = C_lift * W_base + extra
                        grid_cases += 1
                        if check_case(r, c, C_lift, W_lift):
                            grid_ok += 1

    # Deterministic larger random samples.
    samples = 0
    samples_ok = 0
    min_sqrt6_floor_ok = True
    for _ in range(2000):
        r = rng.randint(2, 10**9)
        c = rng.randint(1, 10**6)
        C_lift = rng.randint(1, 10**4)
        # Construct W_base satisfying the generic G6 baseline.
        need = (r - 1 + 6 * c - 1) // (6 * c)
        W_base = math.isqrt(need)
        if W_base * W_base < need:
            W_base += 1
        if W_base == 0:
            W_base = 1
        W_lift = C_lift * W_base + rng.randint(0, 10**5)
        samples += 1
        if check_case(r, c, C_lift, W_lift):
            samples_ok += 1
        # No sub-sqrt speedup: W_lift^2 >= (r-1)/(6c).
        if 6 * c * W_lift * W_lift < r - 1:
            min_sqrt6_floor_ok = False

    # Hand-picked boundary cases: r=2 with r-1=0 and large C_lift.
    edge_ok = True
    for r, c, C_lift, W_lift in [
        (2, 1, 1, 1),
        (2, 1000, 5000, 5000),
        (3, 1, 1, 1),
        (7, 1, 1, 1),
        (7, 1, 2, 2),
        (1000003, 1, 1, 409),
        (1000003, 1, 3, 1227),
    ]:
        if not check_case(r, c, C_lift, W_lift):
            edge_ok = False

    all_ok = (
        grid_cases == grid_ok
        and samples == samples_ok
        and edge_ok
        and min_sqrt6_floor_ok
    )
    summary = {
        "ok": all_ok,
        "grid_r_limit": max_r_grid,
        "grid_c_limit": max_c_grid,
        "grid_W_base_limit": max_w_grid,
        "grid_cases_checked": grid_cases,
        "grid_cases_passed": grid_ok,
        "all_grid_H2_inequalities": grid_cases == grid_ok,
        "large_samples_checked": samples,
        "large_samples_passed": samples_ok,
        "all_large_H2_inequalities": samples == samples_ok,
        "edge_cases_ok": edge_ok,
        "no_sub_sqrt_r_speedup": min_sqrt6_floor_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
