#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11188 (ECDLP.R1141.H1)."""
import json
import random


def h1(r, N, c, C, Wf, Wa, Wt):
    if not (N >= 1 and c >= 1 and C >= 1
            and c * N * Wf * Wf >= r
            and c * Wa * Wa >= N * r
            and Wt >= Wa + N * C):
        return True
    return (c * N * Wf * Wf >= r
            and c * Wt * Wt >= N * r
            and c * Wt * Wt >= N * r + c * (N * C) ** 2)


def main():
    grid = grid_ok = 0
    for N in range(1, 5):
        for c in range(1, 4):
            for C in range(1, 4):
                for Wf in range(0, 5):
                    for r in range(0, min(c * N * Wf * Wf, 10) + 1):
                        for Wa in range(0, 5):
                            if c * Wa * Wa < N * r:
                                continue
                            for ex in (0, 1, 2):
                                Wt = Wa + N * C + ex
                                grid += 1
                                if h1(r, N, c, C, Wf, Wa, Wt):
                                    grid_ok += 1
    rng = random.Random(114101)
    rnd = rnd_ok = 0
    for _ in range(5000):
        N = rng.randint(1, 1000)
        c = rng.randint(1, 1000)
        C = rng.randint(1, 1000)
        Wf = rng.randint(0, 1000)
        r = rng.randint(0, c * N * Wf * Wf + 5)
        minWa = (N * r + c - 1) // c
        Wa = int(minWa ** 0.5) + 2
        Wt = Wa + N * C + rng.randint(0, 1000)
        rnd += 1
        if h1(r, N, c, C, Wf, Wa, Wt):
            rnd_ok += 1
    sq = sq_ok = 0
    for a in range(0, 80):
        for b in range(0, 80):
            sq += 1
            if a * a + b * b <= (a + b) ** 2:
                sq_ok += 1
    out = {
        "task": "T-11188",
        "ok": grid == grid_ok and rnd == rnd_ok and sq == sq_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "sumsq_cases_checked": sq,
        "sumsq_cases_passed": sq_ok,
    }
    print("T-11188 R1141.H1 multi-target batch work verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"sumsq={sq}/{sq_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
