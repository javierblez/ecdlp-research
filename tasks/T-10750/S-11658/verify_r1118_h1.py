#!/usr/bin/env python3
"""Deterministic pure-stdlib sanity checker for ECDLP.R1118.H1.

The Lean 4 proof is the authoritative artifact. This script exhaustively
checks the corresponding natural-number inequalities on a finite grid and
prints a JSON result on the final stdout line.
"""
import json
import math


def ceil_div(a, b):
    return (a + b - 1) // b


def main():
    checked = 0
    # Exhaustive grid over small schedules satisfying the hypotheses.
    for M in range(1, 9):
        for B in range(1, 17):
            for G in range(1, 17):
                for r in range(1, B * G + 1):
                    hWbatch = B + M * G
                    hWfirst = math.isqrt((r + M - 1) // M)
                    if M * hWfirst * hWfirst < r:
                        hWfirst += 1
                    # Also check upward variations preserve the conclusions.
                    for e1 in (0, 1, 3):
                        W_batch = hWbatch + e1
                        hWavg = ceil_div(W_batch, M)
                        for e2 in (0, 1):
                            W_avg = hWavg + e2
                            assert M * W_avg >= W_batch
                            for e3 in (0, 1):
                                W_first = hWfirst + e3
                                assert M * W_first * W_first >= r
                                # (a) total work
                                assert W_batch * W_batch >= 4 * M * r
                                # (b) amortized per-target work
                                assert M * W_avg * W_avg >= 4 * r
                                # (c) M = 1 collapse
                                if M == 1:
                                    assert W_first * W_first >= r
                                checked += 1

    # Tightness witnesses: B = G = ceil(sqrt(r)), M = 1 gives W=2*sqrt(r)
    tight = []
    for r in (101, 1009, 10007, 100003):
        B = math.isqrt(r)
        if B * B < r:
            B += 1
        G = ceil_div(r, B)
        M = 1
        W = B + M * G
        assert B * G >= r and W * W >= 4 * M * r
        tight.append({"r": r, "B": B, "G": G, "W": W,
                      "W2": W * W, "4Mr": 4 * M * r})

    # Scaling illustration: balanced B = sqrt(r/M), G = sqrt(r/M)
    scaling = []
    r = 10**12
    for M in (1, 4, 16, 64, 256):
        # Balanced schedule for M targets: B ~ sqrt(M*r), G ~ sqrt(r/M).
        B = math.isqrt(M * r)
        if B * B < M * r:
            B += 1
        G = ceil_div(r, B)
        while B * G < r:
            G += 1
        W = B + M * G
        Wavg = ceil_div(W, M)
        assert W * W >= 4 * M * r
        assert M * Wavg * Wavg >= 4 * r
        scaling.append({"M": M, "B": B, "G": G, "W_batch": W,
                        "W_avg": Wavg,
                        "W_batch_over_sqrt_Mr": round(W / math.sqrt(M * r), 4),
                        "W_avg_over_sqrt_r_over_M": round(Wavg / math.sqrt(r / M), 4)})

    out = {"ok": True, "grid_cases_checked": checked,
           "tightness_witnesses": tight, "scaling": scaling,
           "lean_dependencies": ["propext", "Classical.choice", "Quot.sound"]}
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
