#!/usr/bin/env python3
"""Deterministic verifier for T-11066 (ECDLP.R1032.H2).

Pure-stdlib numerical cross-check of the integer implication
  (r - 1 <= 6*c*W_step^2, M_coz >= 5, W_mul >= M_coz*W_step)
  => M_coz^2*(r - 1) <= 6*c*W_mul^2 and 25*(r - 1) <= 6*c*W_mul^2
over an exhaustive small grid, edge cases, and deterministic large samples.
The universal proof is R1032.lean.
"""
import json
import math
import random


def check(r, c, W_step, M_coz, W_mul):
    num = r - 1
    if not (num <= 6 * c * W_step * W_step
            and M_coz >= 5 and W_mul >= M_coz * W_step):
        return True
    return (
        M_coz * M_coz * num <= 6 * c * W_mul * W_mul
        and 25 * num <= 6 * c * W_mul * W_mul
    )


def main():
    grid_cases = 0
    grid_passed = 0
    for r in range(2, 151):
        num = r - 1
        for c in range(1, 11):
            for W_step in range(0, 121):
                if num > 6 * c * W_step * W_step:
                    continue
                for M_coz in (5, 6, 7, 9, 20):
                    for extra in (0, 1, 5, 17):
                        W_mul = M_coz * W_step + extra
                        grid_cases += 1
                        if check(r, c, W_step, M_coz, W_mul):
                            grid_passed += 1

    rng = random.Random(113022)
    samples = 0
    passed = 0
    for _ in range(5000):
        r = rng.randint(2, 10**9)
        c = rng.randint(1, 10**6)
        need = (r - 1 + 6 * c - 1) // (6 * c)
        W_step = math.isqrt(need)
        if W_step * W_step < need:
            W_step += 1
        M_coz = rng.randint(5, 10**4)
        W_mul = M_coz * W_step + rng.randint(0, 10**8)
        samples += 1
        if check(r, c, W_step, M_coz, W_mul):
            passed += 1

    edges = [(2, 1, 1, 5, 5), (2, 1, 1, 100, 100),
             (7, 1, 1, 5, 5), (101, 1, 5, 5, 25),
             (1000003, 1, 409, 5, 2045)]
    edge_ok = True
    for row in edges:
        if not check(*row):
            edge_ok = False

    summary = {
        "ok": grid_cases == grid_passed and samples == passed and edge_ok,
        "grid_r_limit": 150,
        "grid_c_limit": 10,
        "grid_W_step_limit": 120,
        "grid_cases_checked": grid_cases,
        "grid_cases_passed": grid_passed,
        "all_grid_H2_inequalities": grid_cases == grid_passed,
        "large_samples_checked": samples,
        "large_samples_passed": passed,
        "all_large_H2_inequalities": samples == passed,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
