#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11178 (ECDLP.R1037.H1)."""
import json
import random


def h1(r, c, q, Cora, Wgrp, Wtot, krank):
    if not (krank <= q and 6 * c * Wgrp * Wgrp >= r - 1
            and Wtot >= q * Cora + Wgrp):
        return True
    return ((q + 1) - krank >= 1
            and 6 * c * Wtot * Wtot >= r - 1
            and 6 * c * Wtot * Wtot >=
            6 * c * (q * Cora) * (q * Cora) + (r - 1))


def main():
    grid = grid_ok = 0
    for c in range(0, 4):
        for q in range(0, 5):
            for Cora in range(0, 4):
                for Wgrp in range(0, 5):
                    maxr = 6 * c * Wgrp * Wgrp + 1
                    for r in range(0, min(maxr, 12) + 1):
                        if 6 * c * Wgrp * Wgrp < r - 1:
                            continue
                        for krank in range(0, q + 2):
                            for ext in (0, 1, 2):
                                Wtot = q * Cora + Wgrp + ext
                                grid += 1
                                if h1(r, c, q, Cora, Wgrp, Wtot, krank):
                                    grid_ok += 1
    rng = random.Random(103701)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        q = rng.randint(0, 1000)
        krank = rng.randint(0, q + 3)
        Cora = rng.randint(0, 1000)
        Wgrp = rng.randint(0, 1000)
        bound_max = 6 * c * Wgrp * Wgrp + 1
        r = rng.randint(0, bound_max + 5)
        Wtot = q * Cora + Wgrp + rng.randint(0, 1000)
        rnd += 1
        if h1(r, c, q, Cora, Wgrp, Wtot, krank):
            rnd_ok += 1
    sq = sq_ok = 0
    for a in range(0, 100):
        for b in range(0, 100):
            sq += 1
            if a * a + b * b <= (a + b) ** 2:
                sq_ok += 1
    out = {
        "task": "T-11178",
        "ok": grid == grid_ok and rnd == rnd_ok and sq == sq_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "sumsq_cases_checked": sq,
        "sumsq_cases_passed": sq_ok,
    }
    print("T-11178 R1037.H1 q-OMDL rank/work conservation verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} "
          f"sumsq={sq}/{sq_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
