#!/usr/bin/env python3
"""Deterministic arithmetic cross-check for ECDLP.R1121.H2.

Pure standard library.  Exhaustively checks the four claimed inequalities on a
dense grid of natural numbers satisfying the hypotheses

    1 <= K,  r <= K * N,  4 * N <= W_win ^ 2,
    K * W_win <= W_all,  K_hit * W_win <= W_avg,  K <= 2 * K_hit

conclusions:

    4 * K * r <= W_all ^ 2
    4 * r        <= W_all ^ 2
    K * r        <= W_avg ^ 2
    r            <= W_avg ^ 2

The final stdout line is a JSON object consumed by the ecdlp harness.
"""
import json
import math


def main() -> None:
    failures = 0
    cases = 0
    checks = 0

    def admissible(K, N, r, W_win, W_all, W_avg, K_hit) -> bool:
        return (K >= 1 and r <= K * N and 4 * N <= W_win * W_win
                and K * W_win <= W_all and K_hit * W_win <= W_avg
                and K <= 2 * K_hit)

    def check_all(K, N, r, W_win, W_all, W_avg, K_hit) -> None:
        nonlocal failures, cases, checks
        if not admissible(K, N, r, W_win, W_all, W_avg, K_hit):
            return
        cases += 1
        all_ok = True
        for name, lhs, rhs in [
            ("4Kr <= W_all^2", 4 * K * r, W_all * W_all),
            ("4r <= W_all^2", 4 * r, W_all * W_all),
            ("Kr <= W_avg^2", K * r, W_avg * W_avg),
            ("r <= W_avg^2", r, W_avg * W_avg),
        ]:
            checks += 1
            if lhs > rhs:
                failures += 1
                all_ok = False
                print("FAIL", name, K, N, r, W_win, W_all, W_avg, K_hit,
                      lhs, rhs)
        if not all_ok:
            print("FAILCASE", K, N, r, W_win, W_all, W_avg, K_hit)

    # Dense exhaustive grid over small values.
    for K in range(1, 13):
        for N in range(0, 21):
            w0 = math.isqrt(4 * N)
            if w0 * w0 < 4 * N:
                w0 += 1
            for r in range(0, K * N + 1):
                for W_win in range(w0, w0 + 4):
                    W_all_min = K * W_win
                    W_avg_min_base = 0
                    for K_hit in range(0, 13):
                        if K > 2 * K_hit:
                            continue
                        W_avg_min = K_hit * W_win
                        for W_all in range(W_all_min, W_all_min + 3):
                            for W_avg in range(W_avg_min, W_avg_min + 3):
                                check_all(K, N, r, W_win, W_all, W_avg,
                                          K_hit)

    # Minimal / near-minimal witnesses for larger instances, including edge
    # cases K = 1, N = 0, r = 0 and large K / N ratios.
    for K in range(1, 81):
        for L in list(range(0, 41)) + [100, 1000, 100000]:
            w0 = math.isqrt(4 * L)
            if w0 * w0 < 4 * L:
                w0 += 1
            r_values = {0, K * L}
            if K * L > 1:
                for k in range(1, 8):
                    r_values.add((k * K * L) // 8)
            for r in sorted(r_values):
                if K * L < r:
                    continue
                for K_hit in [(K + 1) // 2, K, K + 2]:
                    for W_win in (w0, w0 + 1, w0 + 2):
                        W_all = K * W_win
                        W_avg = K_hit * W_win
                        check_all(K, L, r, W_win, W_all, W_avg, K_hit)

    # Explicit scaling demonstration: partition width N = ceil(r / K).
    scaling = []
    for K in [1, 2, 4, 8, 16, 64, 256]:
        r = 10 ** 6
        N = (r + K - 1) // K
        W_win = math.isqrt(4 * N)
        if W_win * W_win < 4 * N:
            W_win += 1
        K_hit = (K + 1) // 2
        W_all = K * W_win
        W_avg = K_hit * W_win
        ok = (admissible(K, N, r, W_win, W_all, W_avg, K_hit)
              and 4 * K * r <= W_all * W_all
              and 4 * r <= W_all * W_all
              and K * r <= W_avg * W_avg
              and r <= W_avg * W_avg)
        if not ok:
            failures += 1
        scaling.append({
            "K": K,
            "r": r,
            "N": N,
            "W_win": W_win,
            "K_hit": K_hit,
            "W_all": W_all,
            "W_avg": W_avg,
            "W_all_squared": W_all * W_all,
            "four_K_r": 4 * K * r,
            "ratio_Wall2_over_4Kr": round((W_all * W_all) / (4 * K * r), 6)
            if 4 * K * r else None,
            "W_avg_squared": W_avg * W_avg,
            "Kr": K * r,
            "ratio_Wavg2_over_Kr": round((W_avg * W_avg) / (K * r), 6)
            if K * r else None,
        })

    result = {
        "ok": failures == 0,
        "failures": failures,
        "admissible_cases": cases,
        "inequality_checks": checks,
        "scaling_examples": scaling,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
