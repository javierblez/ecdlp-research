#!/usr/bin/env python3
"""Deterministic verifier for T-11078 (ECDLP.R1033.H2).

Pure-stdlib numerical cross-check of the integer implication
  (c>=1, 6*c*L1*L2 >= r-1, W1>=L1, W2>=L2, M>=L1, W_2d>=W1+W2)
  => 6*c*W_2d^2 >= 4*(r-1) and 6*c*M*W2 >= r-1
over a small exhaustive grid, deterministic large samples, and edge cases.
The universal proof is R1033.lean.
"""
import json
import math
import random


def check(r, c, L1, L2, W1, W2, M, W2d):
    if not (c >= 1 and 6 * c * L1 * L2 >= r - 1
            and W1 >= L1 and W2 >= L2 and M >= L1
            and W2d >= W1 + W2):
        return True
    return (6 * c * W2d * W2d >= 4 * (r - 1)
            and 6 * c * M * W2 >= r - 1)


def main():
    cases = 0
    ok = 0
    for r in range(2, 101):
        num = r - 1
        for c in range(1, 5):
            for L1 in range(0, 9):
                for L2 in range(0, 9):
                    if 6 * c * L1 * L2 < num:
                        continue
                    for W1 in range(L1, L1 + 3):
                        for W2 in range(L2, L2 + 3):
                            for M in range(L1, L1 + 3):
                                for extra in (0, 1, 3):
                                    W2d = W1 + W2 + extra
                                    cases += 1
                                    if check(r, c, L1, L2, W1, W2, M, W2d):
                                        ok += 1
    rng = random.Random(103302)
    big_cases = 0
    big_ok = 0
    for _ in range(5000):
        r = rng.randint(2, 10**9)
        c = rng.randint(1, 10**4)
        L1 = rng.randint(0, 10**4)
        L2 = rng.randint(0, 10**4)
        if 6 * c * L1 * L2 < r - 1:
            need = (r - 1 + 6 * c - 1) // (6 * c)
            L2 = max(L2, (need + max(1, L1) - 1) // max(1, L1))
        W1 = L1 + rng.randint(0, 10**3)
        W2 = L2 + rng.randint(0, 10**3)
        M = L1 + rng.randint(0, 10**3)
        W2d = W1 + W2 + rng.randint(0, 10**6)
        big_cases += 1
        if check(r, c, L1, L2, W1, W2, M, W2d):
            big_ok += 1
    edges = [
        (2, 1, 0, 0, 0, 0, 0, 0),
        (2, 1, 1, 1, 1, 1, 1, 2),
        (101, 1, 5, 5, 5, 5, 5, 10),
        (1000003, 1, 100, 100, 100, 100, 100, 200),
    ]
    edge_ok = all(check(*row) for row in edges)
    summary = {
        "ok": cases == ok and big_cases == big_ok and edge_ok,
        "grid_cases_checked": cases,
        "grid_cases_passed": ok,
        "all_grid_H2_inequalities": cases == ok,
        "large_samples_checked": big_cases,
        "large_samples_passed": big_ok,
        "all_large_H2_inequalities": big_cases == big_ok,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
