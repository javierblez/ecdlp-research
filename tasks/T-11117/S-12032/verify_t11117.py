#!/usr/bin/env python3
"""Deterministic verifier for T-11117 (ECDLP.R1034.H2)."""
import json
import random


def h2(en, r, K, c, Cb, Ca, Cv, Wwc):
    if not (Cv >= 1 and Wwc <= K * (Cb + Ca + Cv) and 6 * c * Wwc * Wwc >= r - 1
            and Ca >= Cb + Cv):
        return True
    S = Cb + Ca + Cv
    return (6 * c * K * K * S * S >= r - 1
            and 24 * c * K * K * Ca * Ca >= r - 1)


def main():
    grid = grid_ok = 0
    for r in range(1, 40):
        for K in range(1, 6):
            for c in range(1, 5):
                for Cb in range(1, 4):
                    for Cv in range(1, 4):
                        for Ca in range(Cb + Cv, Cb + Cv + 4):
                            S = Cb + Ca + Cv
                            wlo = 0
                            while 6 * c * wlo * wlo < r - 1:
                                wlo += 1
                            for Wwc in (wlo, max(0, wlo - 1), K * S,
                                        min(K * S, wlo + 2)):
                                grid += 1
                                if h2(0, r, K, c, Cb, Ca, Cv, Wwc):
                                    grid_ok += 1
    rng = random.Random(103402)
    rand = rand_ok = 0
    for _ in range(5000):
        r = rng.randint(1, 10**9)
        K = rng.randint(1, 10**4)
        c = rng.randint(1, 10**4)
        Cb = rng.randint(1, 10**4)
        Cv = rng.randint(1, 10**4)
        Ca = Cb + Cv + rng.randint(0, 10**4)
        S = Cb + Ca + Cv
        Wwc = rng.randint(0, K * S)
        rand += 1
        if h2(0, r, K, c, Cb, Ca, Cv, Wwc):
            rand_ok += 1
    # Specific factor checks: S <= 2 Ca and 6*c*K^2*(2Ca)^2 = 24*c*K^2*Ca^2
    factor_ok = True
    for Ca in range(1, 30):
        for Cb in range(1, 10):
            for Cv in range(1, 10):
                if Ca >= Cb + Cv:
                    S = Cb + Ca + Cv
                    if not (S <= 2 * Ca):
                        factor_ok = False
                    K = 3
                    c = 5
                    if 6 * c * K * K * (2 * Ca) ** 2 != 24 * c * K * K * Ca ** 2:
                        factor_ok = False
    summary = {
        "ok": grid == grid_ok and rand == rand_ok and factor_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rand,
        "random_cases_passed": rand_ok,
        "factor6_factor24_identities_ok": factor_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
