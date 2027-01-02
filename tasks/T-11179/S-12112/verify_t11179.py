#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11179 (ECDLP.R1037.H2)."""
import json
import random


def h2(r, c, q, qmax, Cora, Wavg, Wtot):
    if not (q <= qmax and (q + 1) * Wavg >= Wtot
            and 6 * c * Wtot * Wtot >=
            6 * c * (q * Cora) * (q * Cora) + (r - 1)):
        return True
    return (6 * c * ((q + 1) * Wavg) ** 2 >=
            6 * c * (q * Cora) ** 2 + (r - 1)
            and 6 * c * ((qmax + 1) * Wavg) ** 2 >= r - 1)


def main():
    grid = grid_ok = 0
    for c in range(0, 3):
        for q in range(0, 4):
            for qmax in range(q, min(q + 3, 5)):
                for Cora in range(0, 4):
                    for Wavg in range(0, 4):
                        for Wtot in range(0, (q + 1) * Wavg + 2):
                            bound_min = 6 * c * (q * Cora) ** 2
                            for r in range(0, min(6 * c * Wtot * Wtot - bound_min + 2, 12) + 1):
                                if 6 * c * Wtot * Wtot < bound_min + (r - 1):
                                    continue
                                grid += 1
                                if h2(r, c, q, qmax, Cora, Wavg, Wtot):
                                    grid_ok += 1
    rng = random.Random(103702)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        q = rng.randint(0, 500)
        qmax = q + rng.randint(0, 500)
        Cora = rng.randint(0, 1000)
        Wavg = rng.randint(0, 1000)
        Wtot = rng.randint(0, (q + 1) * Wavg + 1000)
        bound_min = 6 * c * (q * Cora) ** 2
        max_r = 6 * c * Wtot * Wtot - bound_min + 1
        r = rng.randint(0, max(0, max_r) + 5)
        rnd += 1
        if h2(r, c, q, qmax, Cora, Wavg, Wtot):
            rnd_ok += 1
    out = {
        "task": "T-11179",
        "ok": grid == grid_ok and rnd == rnd_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
    }
    print("T-11179 R1037.H2 q-OMDL amortized per-target verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
