#!/usr/bin/env python3
"""Deterministic verifier for T-11137 (ECDLP.R1137.H1)."""
import json
import random


def h1(r, en, ed, c, T):
    if not (c >= 1 and en >= 1 and T >= 2
            and 2 * en * r <= ed * (T + 2) ** 2 and ed <= c * en):
        return True
    return 2 * r <= c * (T + 2) ** 2 and r <= 2 * c * T * T


def main():
    grid = grid_ok = 0
    for c in range(1, 5):
        for en in range(1, 5):
            for ed in range(1, c * en + 1):
                for T in range(2, 9):
                    max_r = ed * (T + 2) ** 2 // (2 * en)
                    for r in range(0, max_r + 1):
                        grid += 1
                        if h1(r, en, ed, c, T):
                            grid_ok += 1
    rng = random.Random(113701)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 10**4)
        en = rng.randint(1, 10**4)
        ed = rng.randint(1, c * en)
        T = rng.randint(2, 10**4)
        r = rng.randint(1, ed * (T + 2) ** 2 // (2 * en) + 1)
        rnd += 1
        if h1(r, en, ed, c, T):
            rnd_ok += 1
    out = {
        "ok": grid == grid_ok and rnd == rnd_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
    }
    print(json.dumps(out, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
