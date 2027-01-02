#!/usr/bin/env python3
"""Deterministic verifier for T-11120 (ECDLP.R1136.H2)."""
import json
import random


def h2(r, s, K, c, W, C, Wt):
    if not (c >= 1 and c * W >= s and K * s >= r and C >= 1
            and Wt >= W + K * C):
        return True
    return c * Wt * Wt >= 4 * C * r and c * Wt * Wt >= 4 * r


def main():
    grid = grid_ok = 0
    for c in range(1, 5):
        for W in range(0, 7):
            for s in range(0, c * W + 1):
                for K in range(0, 6):
                    for r in range(0, K * s + 1):
                        for C in range(1, 5):
                            for ex in range(0, 3):
                                Wt = W + K * C + ex
                                grid += 1
                                if h2(r, s, K, c, W, C, Wt):
                                    grid_ok += 1
    rng = random.Random(113602)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 100)
        W = rng.randint(0, 10**4)
        s = rng.randint(0, c * W)
        K = rng.randint(0, 1000)
        r = rng.randint(0, K * s)
        C = rng.randint(1, 1000)
        Wt = W + K * C + rng.randint(0, 10000)
        rnd += 1
        if h2(r, s, K, c, W, C, Wt):
            rnd_ok += 1
    edges = [(0, 0, 0, 1, 0, 1, 1), (1, 1, 1, 1, 1, 1, 2),
             (100, 50, 2, 2, 25, 5, 35), (16, 4, 4, 4, 1, 1, 5)]
    edge_ok = all(h2(*row) for row in edges)
    out = {
        "ok": grid == grid_ok and rnd == rnd_ok and edge_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(out, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
