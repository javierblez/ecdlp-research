#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11166 (ECDLP.R1036.H2)."""
import json
import math
import random


def h2(r, c, Q, Crep, Wagm, Wtot, Cext):
    premises = (Crep >= 1 and r - 1 <= 6 * c * Q * Q
                and Wagm >= Q * Crep and Wtot >= Wagm + Cext)
    if not premises:
        return True
    return (6 * c * Wagm * Wagm >= Crep * Crep * (r - 1)
            and 6 * c * Wtot * Wtot >= Crep * Crep * (r - 1))


def main():
    grid = grid_ok = 0
    for r in (0, 1, 2, 3, 7, 13, 25, 100, 1000):
        for c in (0, 1, 2, 3):
            for Q in range(0, 5):
                for Crep in range(1, 5):
                    minW = Q * Crep
                    for extraW in (0, 1, 3):
                        Wagm = minW + extraW
                        for Cext in (0, 1, 2, 5):
                            Wtot = Wagm + Cext + (extraW % 2)
                            grid += 1
                            if h2(r, c, Q, Crep, Wagm, Wtot, Cext):
                                grid_ok += 1
    rng = random.Random(103602)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(0, 10**6)
        Q = rng.randint(0, 10**6)
        Crep = rng.randint(1, 10**6)
        r = rng.randint(0, 6 * c * Q * Q + 5)
        Wagm = Q * Crep + rng.randint(0, 10**6)
        Cext = rng.randint(0, 10**6)
        Wtot = Wagm + Cext + rng.randint(0, 10**6)
        rnd += 1
        if h2(r, c, Q, Crep, Wagm, Wtot, Cext):
            rnd_ok += 1
    # Calibrated sqrt(6) baseline: for c=Crep=1, the smallest W with
    # 6 W^2 >= r-1 is floor/ceil around sqrt((r-1)/6).
    baseline = baseline_ok = 0
    for r in range(0, 5001):
        target = r - 1 if r >= 1 else 0
        W = math.isqrt((target + 5) // 6)
        while 6 * W * W < target:
            W += 1
        while W > 0 and 6 * (W - 1) * (W - 1) >= target:
            W -= 1
        baseline += 1
        if 6 * W * W >= target and (W == 0 or 6 * (W - 1) * (W - 1) < target):
            baseline_ok += 1
    out = {
        "task": "T-11166",
        "ok": grid == grid_ok and rnd == rnd_ok and baseline == baseline_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "baseline_cases_checked": baseline,
        "baseline_cases_passed": baseline_ok,
    }
    print("T-11166 R1036.H2 representation-overhead verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"baseline={baseline}/{baseline_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
