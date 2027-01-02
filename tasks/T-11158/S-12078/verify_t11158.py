#!/usr/bin/env python3
"""Deterministic verifier for T-11158 (ECDLP.R1139.H2)."""
import json
import random


def h2(r, B, g, sn, sd, Wr, Wla, Wg):
    if not (B >= 1 and g >= 1 and sn >= 1 and sn * r <= sd * B * B
            and sn * Wr >= B * sd * g and Wla >= g * B * B
            and Wg >= Wr + Wla):
        return True
    return B * Wr >= g * r and Wg ** 3 >= 3 * g ** 3 * r * r


def main():
    grid = grid_ok = 0
    rng = random.Random(113902)
    for B in range(1, 5):
        for g in range(1, 4):
            for sn in range(1, 4):
                for sd in range(1, 4):
                    maxr = sd * B * B // sn
                    for r in range(0, maxr + 1, max(1, maxr // 4 + 1)):
                        minWr = (B * sd * g + sn - 1) // sn
                        for ex in (0, 1):
                            Wr = minWr + ex
                            Wla = g * B * B + ex
                            Wg = Wr + Wla + ex
                            grid += 1
                            if h2(r, B, g, sn, sd, Wr, Wla, Wg):
                                grid_ok += 1
    rnd = rnd_ok = 0
    for _ in range(5000):
        B = rng.randint(1, 500)
        g = rng.randint(1, 500)
        sn = rng.randint(1, 500)
        sd = rng.randint(1, 500)
        r = rng.randint(0, sd * B * B // sn)
        minWr = (B * sd * g + sn - 1) // sn
        Wr = minWr + rng.randint(0, 500)
        Wla = g * B * B + rng.randint(0, 500)
        Wg = Wr + Wla + rng.randint(0, 500)
        rnd += 1
        if h2(r, B, g, sn, sd, Wr, Wla, Wg):
            rnd_ok += 1
    cubic_ok = all(3 * x * x * y <= (x + y) ** 3
                   for x in range(0, 40) for y in range(0, 40))
    out = {
        "ok": grid == grid_ok and rnd == rnd_ok and cubic_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "cubic_identity_grid_ok": cubic_ok,
    }
    print(json.dumps(out, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
