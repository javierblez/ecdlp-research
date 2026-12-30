#!/usr/bin/env python3
"""Deterministic arithmetic cross-check for ECDLP.R1102.H2.

Pure standard library.  Exhaustively checks the two claimed inequalities on a
dense grid of natural numbers satisfying the hypotheses

    1 <= M,  M * L >= r,  w * w >= 4 * L.

The final stdout line is a JSON object consumed by the ecdlp harness.
"""
import json
import math


def main():
    failures = 0
    cases = 0
    inequality_checks = 0

    # Dense exhaustive grid: M in [1,12], L in [0,20], r in [0, M*L],
    # w in [0, 2*isqrt(L)+10].  All admissible triples (M,L,r) and all
    # sufficiently large witnesses w are tested.
    for M in range(1, 13):
        for L in range(0, 21):
            w_limit = 2 * math.isqrt(L) + 10
            for r in range(0, M * L + 1):
                for w in range(0, w_limit + 1):
                    if M * L >= r and w * w >= 4 * L:
                        cases += 1
                        lhs = (M * w) * (M * w)
                        if lhs < 4 * M * r:
                            failures += 1
                            print("FAIL1", M, L, r, w, lhs, 4 * M * r)
                        if lhs < 4 * r:
                            failures += 1
                            print("FAIL2", M, L, r, w, lhs, 4 * r)
                        inequality_checks += 2

    # Minimal and near-minimal witnesses for larger instances, including
    # edge cases M=1, L=0, r=0 and large M/L ratios.
    for M in range(1, 81):
        for L in list(range(0, 41)) + [100, 1000, 100000]:
            w0 = math.isqrt(4 * L)
            if w0 * w0 < 4 * L:
                w0 += 1
            # r values: 0, M*L, and a deterministic spread below M*L
            r_values = {0, M * L}
            if M * L > 1:
                for k in range(1, 8):
                    r_values.add((k * M * L) // 8)
            for r in sorted(r_values):
                if M * L < r:
                    continue
                for dw in range(0, 5):
                    w = w0 + dw
                    if w * w >= 4 * L and M * L >= r:
                        cases += 1
                        lhs = (M * w) * (M * w)
                        if lhs < 4 * M * r or lhs < 4 * r:
                            failures += 1
                            print("FAILB", M, L, r, w, lhs, 4 * M * r, 4 * r)
                        inequality_checks += 2

    # Explicit scaling demonstration: partition width L = ceil(r/M).
    scaling = []
    for M in [1, 2, 4, 8, 16, 64, 256]:
        r = 10 ** 6
        L = (r + M - 1) // M
        w = math.isqrt(4 * L)
        if w * w < 4 * L:
            w += 1
        lhs = (M * w) ** 2
        ok = (M * L >= r) and (w * w >= 4 * L) and lhs >= 4 * M * r and lhs >= 4 * r
        if not ok:
            failures += 1
        scaling.append({
            "M": M,
            "r": r,
            "L": L,
            "w": w,
            "total_work_squared": lhs,
            "four_M_r": 4 * M * r,
            "ratio_W2_over_Mr": round(lhs / (4 * M * r), 6) if 4 * M * r else None,
        })

    result = {
        "ok": failures == 0,
        "failures": failures,
        "admissible_cases": cases,
        "inequality_checks": inequality_checks,
        "scaling_examples": scaling,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
