#!/usr/bin/env python3
"""Deterministic verifier for T-11129 (ECDLP.R1035.H1)."""
import json
import random


def h1(r, h, n, b0, lam):
    if not (r >= 5 and 2 * h + 1 == r and b0 <= n):
        return True
    return ((2 * (h + 1)) % r == 1
            and (2 * ((n - b0) * (h + 1)) + b0) % r == n % r
            and ((lam * (h + 1)) * (2 * n)) % r == (lam * n) % r)


def main():
    grid = grid_ok = 0
    for h in range(2, 30):
        r = 2 * h + 1
        for n in range(0, 25):
            for b0 in range(0, n + 1):
                for lam in (0, 1, 2, 3, 7, 13, r - 1, r, r + 5):
                    grid += 1
                    if h1(r, h, n, b0, lam):
                        grid_ok += 1
    rng = random.Random(103501)
    rnd = rnd_ok = 0
    for _ in range(5000):
        h = rng.randint(2, 10**9)
        r = 2 * h + 1
        n = rng.randint(0, 10**12)
        b0 = rng.randint(0, n)
        lam = rng.randint(0, 10**12)
        rnd += 1
        if h1(r, h, n, b0, lam):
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
