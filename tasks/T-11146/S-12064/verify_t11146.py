#!/usr/bin/env python3
"""Deterministic verifier for T-11146 (ECDLP.R1138.H1)."""
import json
import random


def h1(B, R, sn, sd, Nr, C, W):
    if not (B >= 1 and sd >= 1 and R >= B + 1 and sn >= 1 and Nr * sn >= R * sd
            and C >= 1 and W >= Nr * C):
        return True
    return sn * W >= (B + 1) * sd * C and sn * W >= B * sd


def main():
    grid = grid_ok = 0
    for B in range(1, 5):
        for sn in range(1, 4):
            for sd in range(1, 4):
                for C in range(1, 4):
                    for R in range(B + 1, B + 4):
                        minNr = (R * sd + sn - 1) // sn
                        for Nr in (minNr, minNr + 1):
                            for ex in (0, 2):
                                W = Nr * C + ex
                                grid += 1
                                if h1(B, R, sn, sd, Nr, C, W):
                                    grid_ok += 1
    rng = random.Random(113801)
    rnd = rnd_ok = 0
    for _ in range(5000):
        B = rng.randint(1, 1000)
        R = B + 1 + rng.randint(0, 1000)
        sn = rng.randint(1, 1000)
        sd = rng.randint(1, 1000)
        minNr = (R * sd + sn - 1) // sn
        Nr = minNr + rng.randint(0, 100)
        C = rng.randint(1, 1000)
        W = Nr * C + rng.randint(0, 10000)
        rnd += 1
        if h1(B, R, sn, sd, Nr, C, W):
            rnd_ok += 1
    edges = [(1, 2, 1, 1, 2, 1, 2), (3, 4, 2, 3, 6, 5, 30),
             (10, 11, 7, 5, 8, 1, 8)]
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
