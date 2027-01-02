#!/usr/bin/env python3
"""Deterministic verifier for T-11147 (ECDLP.R1138.H2)."""
import json
import random


def h2(r, B, sn, sd, w, Wr, Wla, Wic):
    if not (B >= 1 and sn >= 1 and sn * r <= sd * B * B
            and sn * Wr >= B * sd and Wla >= w * B * B
            and Wic >= Wr + Wla):
        return True
    return B * Wr >= r and Wic ** 3 >= 3 * w * r * r


def main():
    grid = grid_ok = 0
    for B in range(1, 5):
        for sn in range(1, 4):
            for sd in range(1, 4):
                for w in range(1, 4):
                    maxr = sd * B * B // sn
                    for r in range(0, maxr + 1):
                        minWr = (B * sd + sn - 1) // sn
                        for ex in (0, 1):
                            Wr = minWr + ex
                            Wla = w * B * B + ex
                            Wic = Wr + Wla + ex
                            grid += 1
                            if h2(r, B, sn, sd, w, Wr, Wla, Wic):
                                grid_ok += 1
    rng = random.Random(113802)
    rnd = rnd_ok = 0
    for _ in range(5000):
        B = rng.randint(1, 1000)
        sn = rng.randint(1, 1000)
        sd = rng.randint(1, 1000)
        w = rng.randint(1, 1000)
        r = rng.randint(0, sd * B * B // sn)
        minWr = (B * sd + sn - 1) // sn
        Wr = minWr + rng.randint(0, 1000)
        Wla = w * B * B + rng.randint(0, 1000)
        Wic = Wr + Wla + rng.randint(0, 1000)
        rnd += 1
        if h2(r, B, sn, sd, w, Wr, Wla, Wic):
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
