#!/usr/bin/env python3
"""Deterministic verifier for T-11082 (ECDLP.R1132.H1).

Pure-stdlib numerical cross-check of the integer implication
  (M>=1, k>=1, C>=1, W_inv>=k*C, M*R_rem>=r, W_rem^2>=R_rem, W_tot>=W_inv+W_rem)
  => M*W_rem^2 >= r and M*W_tot^2 >= M*(k*C)^2 + r
over small grid, large deterministic samples, and edge cases.
"""
import json
import random


def check(r, M, k, C, W_inv, R_rem, W_rem, W_tot):
    if not (M >= 1 and k >= 1 and C >= 1 and W_inv >= k * C
            and M * R_rem >= r and W_rem * W_rem >= R_rem
            and W_tot >= W_inv + W_rem):
        return True
    return (M * W_rem * W_rem >= r
            and M * W_tot * W_tot >= M * (k * C) ** 2 + r)


def main():
    cases = 0
    ok = 0
    for r in range(0, 40):
        for M in range(1, 6):
            for k in range(1, 5):
                for C in range(1, 5):
                    W_inv_min = k * C
                    for R_rem in range(0, 20):
                        if M * R_rem < r:
                            continue
                        for W_rem in range(0, 7):
                            if W_rem * W_rem < R_rem:
                                continue
                            for W_inv in range(W_inv_min, W_inv_min + 3):
                                for extra in (0, 1, 4):
                                    W_tot = W_inv + W_rem + extra
                                    cases += 1
                                    if check(r, M, k, C, W_inv, R_rem,
                                             W_rem, W_tot):
                                        ok += 1
    rng = random.Random(113201)
    big = 0
    bigok = 0
    for _ in range(5000):
        r = rng.randint(0, 10**9)
        M = rng.randint(1, 10**5)
        k = rng.randint(1, 10**4)
        C = rng.randint(1, 10**4)
        R_rem = rng.randint(0, 10**9)
        if M * R_rem < r:
            R_rem = (r + M - 1) // M
        W_rem = rng.randint(1, 10**6)
        if W_rem * W_rem < R_rem:
            W_rem = int(R_rem ** 0.5) + 1
            while W_rem * W_rem < R_rem:
                W_rem += 1
        W_inv = k * C + rng.randint(0, 10**5)
        W_tot = W_inv + W_rem + rng.randint(0, 10**6)
        big += 1
        if check(r, M, k, C, W_inv, R_rem, W_rem, W_tot):
            bigok += 1
    edges = [
        (0, 1, 1, 1, 1, 0, 0, 1),
        (7, 1, 1, 1, 1, 7, 3, 4),
        (101, 4, 3, 5, 15, 26, 6, 21),
        (1000003, 10, 5, 7, 35, 100001, 317, 400),
    ]
    edge_ok = all(check(*row) for row in edges)
    summary = {
        "ok": cases == ok and big == bigok and edge_ok,
        "grid_cases_checked": cases,
        "grid_cases_passed": ok,
        "large_samples_checked": big,
        "large_samples_passed": bigok,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
