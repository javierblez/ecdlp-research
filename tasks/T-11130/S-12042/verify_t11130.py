#!/usr/bin/env python3
"""Deterministic verifier for T-11130 (ECDLP.R1035.H2)."""
import json
import random


def h2(r, c, k, Cl, Cs, Wf):
    if not (c >= 1 and k >= 1 and Wf <= k * (Cl + Cs)
            and 6 * c * Wf * Wf >= r - 1 and Cs <= Cl):
        return True
    return (6 * c * k * k * (Cl + Cs) ** 2 >= r - 1
            and 24 * c * k * k * Cl * Cl >= r - 1)


def main():
    grid = grid_ok = 0
    for c in range(1, 5):
        for k in range(1, 6):
            for Cl in range(1, 5):
                for Cs in range(1, Cl + 1):
                    S = Cl + Cs
                    for ex in range(0, 3):
                        Wf = k * S - ex if k * S >= ex else 0
                        lo = 0
                        while 6 * c * lo * lo < 1:
                            lo += 1
                        for r in (1, 2, 3, 6 * c * Wf * Wf,
                                  6 * c * Wf * Wf + 1):
                            grid += 1
                            if h2(r, c, k, Cl, Cs, Wf):
                                grid_ok += 1
    rng = random.Random(103502)
    rnd = rnd_ok = 0
    for _ in range(5000):
        c = rng.randint(1, 10**4)
        k = rng.randint(1, 10**4)
        Cl = rng.randint(1, 10**4)
        Cs = rng.randint(1, Cl)
        Wf = rng.randint(0, k * (Cl + Cs))
        r = rng.randint(1, 10**12)
        rnd += 1
        if h2(r, c, k, Cl, Cs, Wf):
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
