#!/usr/bin/env python3
"""Deterministic verifier for T-11138 (ECDLP.R1137.H2)."""
import json
import random


def h2(r, T, m, c, Cg, Cr, W):
    if not (c >= 1 and m >= 1 and Cg >= 1 and Cr >= 2
            and W >= T * Cg + m * Cr and r <= 2 * c * T * T):
        return True
    return (2 * c * W * W >= Cg * Cg * r + 2 * c * (m * Cr) ** 2
            and 2 * c * W * W >= r)


def main():
    grid = grid_ok = 0
    rng = random.Random(113802)
    for r in range(0, 30):
        for T in range(0, 7):
            for m in range(1, 4):
                for c in range(1, 4):
                    for Cg in range(1, 4):
                        for Cr in (2, 3):
                            if r > 2 * c * T * T:
                                continue
                            base = T * Cg + m * Cr
                            for ex in (0, 2, 5):
                                W = base + ex
                                grid += 1
                                if h2(r, T, m, c, Cg, Cr, W):
                                    grid_ok += 1
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 10**4)
        T = rng.randint(0, 10**4)
        m = rng.randint(1, 10**4)
        Cg = rng.randint(1, 10**4)
        Cr = rng.randint(2, 10**4)
        W = T * Cg + m * Cr + rng.randint(0, 10**6)
        r = rng.randint(0, 2 * c * T * T + 1)
        rnd += 1
        if h2(r, T, m, c, Cg, Cr, W):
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
