#!/usr/bin/env python3
"""Deterministic verifier for T-11071 (ECDLP.R1131.H2).

Pure-stdlib numerical cross-check of the integer implication
  (q <= 2, alpha >= 1, q*L*R >= S, W_gr >= alpha*(L+R))
  => q*W_gr^2 >= 4*alpha^2*S and W_gr^2 >= 2*alpha^2*S
over an exhaustive small grid, edge cases, and deterministic large samples.
The universal proof is R1131.lean.
"""
import json
import random


def check(q, alpha, L, R, S, W_gr):
    if not (q <= 2 and alpha >= 1 and q * L * R >= S
            and W_gr >= alpha * (L + R)):
        return True
    return (
        q * W_gr * W_gr >= 4 * alpha * alpha * S
        and W_gr * W_gr >= 2 * alpha * alpha * S
    )


def main():
    grid_cases = 0
    grid_passed = 0
    for q in range(0, 3):
        for alpha in range(1, 5):
            for L in range(0, 9):
                for R in range(0, 9):
                    maxS = q * L * R
                    for S in range(0, maxS + 1):
                        baseW = alpha * (L + R)
                        for extra in (0, 1, 5, 13):
                            W_gr = baseW + extra
                            grid_cases += 1
                            if check(q, alpha, L, R, S, W_gr):
                                grid_passed += 1

    rng = random.Random(113102)
    samples = 0
    passed = 0
    for _ in range(5000):
        q = rng.randint(0, 2)
        alpha = rng.randint(1, 10**4)
        L = rng.randint(0, 10**6)
        R = rng.randint(0, 10**6)
        S = rng.randint(0, q * L * R) if q * L * R else 0
        W_gr = alpha * (L + R) + rng.randint(0, 10**9)
        samples += 1
        if check(q, alpha, L, R, S, W_gr):
            passed += 1

    edges = [
        (0, 1, 0, 0, 0, 0),
        (2, 1, 1, 1, 2, 2),
        (2, 1, 2, 2, 8, 4),
        (1, 1, 2, 2, 4, 4),
        (2, 5, 10, 20, 400, 150),
        (2, 100, 0, 0, 0, 0),
    ]
    edge_ok = True
    for row in edges:
        q, alpha, L, R, S, W_gr = row
        hyp = (q <= 2 and alpha >= 1 and q * L * R >= S
               and W_gr >= alpha * (L + R))
        if hyp and not check(*row):
            edge_ok = False

    summary = {
        "ok": grid_cases == grid_passed and samples == passed and edge_ok,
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
