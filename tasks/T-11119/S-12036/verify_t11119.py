#!/usr/bin/env python3
"""Deterministic verifier for T-11119 (ECDLP.R1136.H1)."""
import json
import random


def h1(s, d, c, W, M):
    if not (c >= 1 and c * d >= s and W >= d and M >= d):
        return True
    return (c * W >= s and c * M >= s and c * c * (W * M) >= s * s)


def main():
    grid = grid_ok = 0
    for d in range(0, 12):
        for c in range(1, 6):
            for s in range(0, c * d + 1):
                for eW in range(0, 4):
                    for eM in range(0, 4):
                        W = d + eW
                        M = d + eM
                        grid += 1
                        if h1(s, d, c, W, M):
                            grid_ok += 1
    rng = random.Random(113601)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 1000)
        d = rng.randint(0, 100000)
        s = rng.randint(0, c * d)
        W = d + rng.randint(0, 100000)
        M = d + rng.randint(0, 100000)
        rnd += 1
        if h1(s, d, c, W, M):
            rnd_ok += 1
    edges = [(0, 0, 1, 0, 0), (7, 3, 3, 3, 3), (100, 25, 4, 25, 25),
             (2, 1, 2, 1, 1)]
    edge_ok = all(h1(*row) for row in edges)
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
