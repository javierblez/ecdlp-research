#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11189 (ECDLP.R1141.H2)."""
import json
import random


def h2(r, N, Nmax, c, C, Wa, Wt):
    if not (N >= 1 and N <= Nmax and N * Wa >= Wt
            and c * Wt * Wt >= N * r + c * (N * C) ** 2):
        return True
    return (c * (N * Wa) ** 2 >= N * r + c * (N * C) ** 2
            and c * N * Wa * Wa >= r
            and c * Nmax * Wa * Wa >= r)


def main():
    grid = grid_ok = 0
    for N in range(1, 5):
        for Nmax in range(N, min(N + 3, 6)):
            for c in range(0, 3):
                for C in range(0, 3):
                    for Wa in range(0, 5):
                        for Wt in range(0, N * Wa + 2):
                            base = c * (N * C) ** 2
                            maxr = min((c * Wt * Wt - base) // N, 10) if c * Wt * Wt >= base else -1
                            for r in range(0, maxr + 1):
                                if c * Wt * Wt < N * r + base:
                                    continue
                                grid += 1
                                if h2(r, N, Nmax, c, C, Wa, Wt):
                                    grid_ok += 1
    rng = random.Random(114102)
    rnd = rnd_ok = 0
    for _ in range(5000):
        N = rng.randint(1, 500)
        Nmax = N + rng.randint(0, 500)
        c = rng.randint(0, 1000)
        C = rng.randint(0, 1000)
        Wa = rng.randint(0, 1000)
        Wt = rng.randint(0, N * Wa + 1000)
        base = c * (N * C) ** 2
        maxr = (c * Wt * Wt - base) // N if c * Wt * Wt >= base else -1
        r = rng.randint(0, max(0, maxr) + 5)
        rnd += 1
        if h2(r, N, Nmax, c, C, Wa, Wt):
            rnd_ok += 1
    sq = sq_ok = 0
    for a in range(0, 80):
        for b in range(0, 80):
            sq += 1
            if a * a + b * b <= (a + b) ** 2:
                sq_ok += 1
    out = {
        "task": "T-11189",
        "ok": grid == grid_ok and rnd == rnd_ok and sq == sq_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "sumsq_cases_checked": sq,
        "sumsq_cases_passed": sq_ok,
    }
    print("T-11189 R1141.H2 amortized per-target work verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"sumsq={sq}/{sq_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
