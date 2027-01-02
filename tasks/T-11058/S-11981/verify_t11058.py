#!/usr/bin/env python3
"""Deterministic verifier for T-11058 (ECDLP.R1130.H1).

Pure-stdlib numerical cross-check of the integer implications
  (k >= rho+1, W_lift >= N*C, W_rel >= k^2, W_tot >= W_lift+W_rel)
  => W_tot >= N*C + (rho+1)^2
     and W_tot^2 >= (N*C)^2 + (rho+1)^4
over an exhaustive small grid, edge cases, and deterministic large samples.
The universal proof is the Lean 4 artifact R1130.lean.
"""
import json
import random


def check(k, rho, N, C, W_lift, W_rel, W_tot):
    A = N * C
    B = (rho + 1) ** 2
    return (
        W_tot >= A + B
        and W_tot * W_tot >= A * A + (rho + 1) ** 4
        and W_tot * W_tot >= A * A + B * B
    )


def main():
    grid_cases = 0
    grid_passed = 0
    for k in range(0, 25):
        for rho in range(0, k):
            for N in range(0, 8):
                for C in range(0, 5):
                    A = N * C
                    for e1 in (0, 1, 3):
                        W_lift = A + e1
                        for e2 in (0, 1, 5):
                            W_rel = k * k + e2
                            for e3 in (0, 1, 4):
                                W_tot = W_lift + W_rel + e3
                                grid_cases += 1
                                if check(k, rho, N, C, W_lift, W_rel, W_tot):
                                    grid_passed += 1

    rng = random.Random(11301)
    samples = 0
    passed = 0
    for _ in range(5000):
        rho = rng.randint(0, 10**6)
        k = rho + 1 + rng.randint(0, 10**4)
        N = rng.randint(0, 10**6)
        C = rng.randint(0, 10**6)
        W_lift = N * C + rng.randint(0, 10**8)
        W_rel = k * k + rng.randint(0, 10**10)
        W_tot = W_lift + W_rel + rng.randint(0, 10**10)
        # Guard against overflow in languages with fixed-width ints; Python
        # arbitrary precision is fine, but keep values bounded for JSON keys.
        samples += 1
        if check(k, rho, N, C, W_lift, W_rel, W_tot):
            passed += 1

    edge_ok = True
    edges = [
        (1, 0, 0, 0, 0, 1, 1),
        (1, 0, 1, 1, 1, 1, 2),
        (5, 4, 3, 7, 21, 25, 46),
        (5, 4, 3, 7, 22, 27, 51),
        (10, 0, 0, 0, 0, 100, 100),
    ]
    for k, rho, N, C, Wl, Wr, Wt in edges:
        if not (k >= rho + 1 and Wl >= N * C and Wr >= k * k
                and Wt >= Wl + Wr and check(k, rho, N, C, Wl, Wr, Wt)):
            edge_ok = False

    summary = {
        "ok": (grid_cases == grid_passed and samples == passed and edge_ok),
        "grid_cases_checked": grid_cases,
        "grid_cases_passed": grid_passed,
        "all_grid_H1_inequalities": grid_cases == grid_passed,
        "large_samples_checked": samples,
        "large_samples_passed": passed,
        "all_large_H1_inequalities": samples == passed,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
