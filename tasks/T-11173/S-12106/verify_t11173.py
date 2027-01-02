#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11173 (ECDLP.R1140.H1)."""
import json
import random


def h1(r, c, S, T, Wpre, Won):
    if not (c >= 1 and S >= 1 and T >= 1 and c * S * T * T >= r
            and Wpre >= S * T and Won >= T):
        return True
    return (c * Wpre * Won >= r
            and c * (Wpre + Won) ** 2 >= 4 * r)


def main():
    grid = grid_ok = 0
    for c in range(1, 4):
        for S in range(1, 4):
            for T in range(1, 5):
                maxr = c * S * T * T
                for r in range(0, maxr + 1):
                    for ex1 in (0, 1, 2):
                        Wpre = S * T + ex1
                        for ex2 in (0, 1, 2):
                            Won = T + ex2
                            grid += 1
                            if h1(r, c, S, T, Wpre, Won):
                                grid_ok += 1
    rng = random.Random(114001)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 1000)
        S = rng.randint(1, 1000)
        T = rng.randint(1, 1000)
        r = rng.randint(0, c * S * T * T + 5)
        Wpre = S * T + rng.randint(0, 1000)
        Won = T + rng.randint(0, 1000)
        if rng.randrange(2):
            Wpre += rng.randint(0, 10000)
        rnd += 1
        if h1(r, c, S, T, Wpre, Won):
            rnd_ok += 1
    amgm = amgm_ok = 0
    for a in range(0, 100):
        for b in range(0, 100):
            amgm += 1
            if 4 * a * b <= (a + b) ** 2:
                amgm_ok += 1
    out = {
        "task": "T-11173",
        "ok": grid == grid_ok and rnd == rnd_ok and amgm == amgm_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "amgm_cases_checked": amgm,
        "amgm_cases_passed": amgm_ok,
    }
    print("T-11173 R1140.H1 non-uniform advice conservation verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"amgm={amgm}/{amgm_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
