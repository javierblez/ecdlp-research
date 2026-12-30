#!/usr/bin/env python3
"""Deterministic arithmetic cross-check for ECDLP.R1097.H2.

No external packages.  It exhaustively tests small stage vectors and
deterministic minimal-work profiles for the pairwise and total-work bounds.
"""
import json
import math
from itertools import product

def ceil_sqrt_div(r, k):
    """Smallest w >= 0 with k * w * w >= r."""
    if r <= 0:
        return 0
    q = (r + k - 1) // k
    w = math.isqrt(q)
    if w * w < q:
        w += 1
    return w

def main():
    failures = 0
    pairwise_checks = 0
    total_checks = 0
    exhaustive_cases = 0
    profile_cases = 0

    # Exhaustive verification over small N, r and all w in bounded range.
    for N in range(1, 5):
        for r in range(0, 41):
            bound = ceil_sqrt_div(r, 1) + 2
            maxw = max(0, bound)
            for ws in product(range(maxw + 1), repeat=N):
                if all((k + 1) * ws[k] * ws[k] >= r for k in range(N)):
                    exhaustive_cases += 1
                    W = sum(ws)
                    total_checks += 1
                    if W * W < N * r:
                        failures += 1
                    for i in range(N):
                        for j in range(N):
                            pairwise_checks += 1
                            if N * ws[i] * ws[j] < r:
                                failures += 1

    # Deterministic minimal and near-minimal work profiles for larger N/r.
    for N in range(1, 13):
        for r in [1, 2, 3, 7, 16, 31, 64, 127, 256, 509, 1021, 4093]:
            base = [ceil_sqrt_div(r, k + 1) for k in range(N)]
            for delta in (0, 1, 2):
                ws = [w + delta for w in base]
                if all((k + 1) * ws[k] * ws[k] >= r for k in range(N)):
                    profile_cases += 1
                    W = sum(ws)
                    total_checks += 1
                    if W * W < N * r:
                        failures += 1
                    for i in range(N):
                        for j in range(N):
                            pairwise_checks += 1
                            if N * ws[i] * ws[j] < r:
                                failures += 1

    # A few concrete highlights for the report.
    highlights = []
    for N, r in [(1, 100), (4, 100), (16, 100), (64, 100)]:
        ws = [ceil_sqrt_div(r, k + 1) for k in range(N)]
        W = sum(ws)
        highlights.append({
            "N": N,
            "r": r,
            "W_minimal_profile": W,
            "W_squared": W * W,
            "N_times_r": N * r,
            "ratio_W2_over_Nr": round((W * W) / (N * r), 4) if N * r else None,
        })

    result = {
        "ok": failures == 0,
        "failures": failures,
        "exhaustive_cases": exhaustive_cases,
        "profile_cases": profile_cases,
        "total_checks": total_checks,
        "pairwise_checks": pairwise_checks,
        "highlights": highlights,
    }
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
