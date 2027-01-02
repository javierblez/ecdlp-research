#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11174 (ECDLP.R1140.H2)."""
import json
import random


def h2(r, c, N, Wpre, Won, Wbatch, Wtot):
    if not (N >= 1 and c >= 1 and c * Wpre * Won >= r
            and Wbatch >= Wpre + N * Won
            and Wtot >= Wpre + Won):
        return True
    return (c * Wbatch ** 2 >= 4 * N * r
            and c * Wtot ** 2 >= 4 * r)


def main():
    grid = grid_ok = 0
    for c in range(1, 4):
        for N in range(1, 4):
            for Wpre in range(0, 5):
                for Won in range(0, 5):
                    maxr = c * Wpre * Won
                    for r in range(0, maxr + 1):
                        for exb in (0, 1, 2):
                            Wbatch = Wpre + N * Won + exb
                            for ext in (0, 1):
                                Wtot = Wpre + Won + ext
                                grid += 1
                                if h2(r, c, N, Wpre, Won, Wbatch, Wtot):
                                    grid_ok += 1
    rng = random.Random(114002)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 1000)
        N = rng.randint(1, 1000)
        Wpre = rng.randint(0, 1000)
        Won = rng.randint(0, 1000)
        r = rng.randint(0, c * Wpre * Won + 5)
        Wbatch = Wpre + N * Won + rng.randint(0, 1000)
        Wtot = Wpre + Won + rng.randint(0, 1000)
        rnd += 1
        if h2(r, c, N, Wpre, Won, Wbatch, Wtot):
            rnd_ok += 1
    amgm = amgm_ok = 0
    for a in range(0, 80):
        for b in range(0, 80):
            amgm += 1
            if 4 * a * b <= (a + b) ** 2:
                amgm_ok += 1
    out = {
        "task": "T-11174",
        "ok": grid == grid_ok and rnd == rnd_ok and amgm == amgm_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "amgm_cases_checked": amgm,
        "amgm_cases_passed": amgm_ok,
    }
    print("T-11174 R1140.H2 multi-target batch amortization verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"amgm={amgm}/{amgm_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
