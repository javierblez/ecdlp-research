#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11195 (ECDLP.R1142.H2)."""
import json
import random


def h2(r, K, X, d, C, Rrem, Wres, Wtot):
    if not (C >= d * d and r <= K * X * Rrem
            and Rrem <= Wres * Wres and Wtot >= K * C + Wres):
        return True
    return (r <= K * X * Wres * Wres
            and 4 * d * d * r <= X * Wtot ** 3)


def main():
    grid = grid_ok = 0
    for d in range(0, 4):
        for C in range(d * d, d * d + 3):
            for K in range(0, 4):
                for X in range(1, 4):
                    for Rrem in range(0, 4):
                        for Wres in range(0, 5):
                            if Rrem > Wres * Wres:
                                continue
                            maxr = K * X * Rrem
                            for r in range(0, min(maxr, 8) + 1):
                                for ex in (0, 1, 2):
                                    Wtot = K * C + Wres + ex
                                    grid += 1
                                    if h2(r, K, X, d, C, Rrem, Wres, Wtot):
                                        grid_ok += 1
    rng = random.Random(114202)
    rnd = rnd_ok = 0
    for _ in range(5000):
        d = rng.randint(0, 100)
        C = d * d + rng.randint(0, 1000)
        K = rng.randint(0, 1000)
        X = rng.randint(1, 1000)
        Rrem = rng.randint(0, 1000)
        Wres = rng.randint(0, 1000)
        r = rng.randint(0, K * X * Rrem + 5)
        Wtot = K * C + Wres + rng.randint(0, 1000)
        rnd += 1
        if h2(r, K, X, d, C, Rrem, Wres, Wtot):
            rnd_ok += 1
    cub = cub_ok = 0
    for a in range(0, 60):
        for b in range(0, 60):
            cub += 1
            if (a + b) ** 3 >= 4 * a * b * b:
                cub_ok += 1
    out = {
        "task": "T-11195",
        "ok": grid == grid_ok and rnd == rnd_ok and cub == cub_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "cubic_cases_checked": cub,
        "cubic_cases_passed": cub_ok,
    }
    print("T-11195 R1142.H2 hybrid Coppersmith-residual verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"cubic={cub}/{cub_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
