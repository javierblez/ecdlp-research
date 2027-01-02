#!/usr/bin/env python3
"""Deterministic verifier for T-11157 (ECDLP.R1139.H1)."""
import json
import random


def h1(B, R, g, sn, sd, Nr, Cs, W):
    if not (B >= 1 and g >= 1 and sd >= 1 and R >= B + 1 and sn >= 1
            and Nr * sn >= R * sd and Cs >= g and W >= Nr * Cs):
        return True
    return sn * W >= (B + 1) * sd * g and sn * W >= B * sd * g


def main():
    grid = grid_ok = 0
    rng = random.Random(113901)
    for B in range(1, 4):
        for g in range(1, 4):
            for sn in range(1, 4):
                for sd in range(1, 4):
                    for R in range(B + 1, B + 3):
                        minNr = (R * sd + sn - 1) // sn
                        for ex in (0, 1):
                            Nr = minNr + ex
                            Cs = g + ex
                            W = Nr * Cs + ex
                            grid += 1
                            if h1(B, R, g, sn, sd, Nr, Cs, W):
                                grid_ok += 1
    rnd = rnd_ok = 0
    for _ in range(5000):
        B = rng.randint(1, 500)
        g = rng.randint(1, 500)
        R = B + 1 + rng.randint(0, 500)
        sn = rng.randint(1, 500)
        sd = rng.randint(1, 500)
        minNr = (R * sd + sn - 1) // sn
        Nr = minNr + rng.randint(0, 100)
        Cs = g + rng.randint(0, 100)
        W = Nr * Cs + rng.randint(0, 1000)
        rnd += 1
        if h1(B, R, g, sn, sd, Nr, Cs, W):
            rnd_ok += 1
    edges = [(1, 2, 1, 1, 1, 2, 1, 2),
             (3, 5, 2, 3, 4, 7, 2, 14),
             (10, 11, 5, 7, 3, 5, 5, 25)]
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
