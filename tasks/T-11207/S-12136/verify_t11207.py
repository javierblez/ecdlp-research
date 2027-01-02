#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11207 (ECDLP.R1143.H1).

Checks the tame-wild trap-coverage and square-root work conservation
implication over an exhaustive natural-number grid and deterministic random
natural-number cases, plus the exact AM-GM inequality 4*a*b <= (a+b)^2.
Also verifies that the theorem hypotheses are jointly satisfiable on
non-trivial grid instances. Final stdout line: ECDLP_RESULT_JSON: <flat
scalar JSON>.
"""
import json
import random


def h1(W, m, Ttame, Twild, Wkang):
    if not (m <= Ttame and W <= m * Twild
            and Ttame + Twild <= Wkang):
        return True, False
    return (W <= Ttame * Twild
            and 4 * W <= Wkang * Wkang), True


def main():
    grid = grid_ok = nontrivial = 0
    for m in range(0, 7):
        for Ttame in range(m, m + 4):
            for Twild in range(0, 7):
                maxW = m * Twild
                for W in range(0, maxW + 1):
                    for extra in (0, 1, 2):
                        Wkang = Ttame + Twild + extra
                        ok, active = h1(W, m, Ttame, Twild, Wkang)
                        grid += 1
                        if ok:
                            grid_ok += 1
                        if active:
                            nontrivial += 1
    rng = random.Random(114301)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        m = rng.randint(0, 1000)
        Ttame = m + rng.randint(0, 1000)
        Twild = rng.randint(0, 1000)
        W = rng.randint(0, m * Twild + 10)
        Wkang = Ttame + Twild + rng.randint(0, 1000)
        ok, active = h1(W, m, Ttame, Twild, Wkang)
        rnd += 1
        if ok:
            rnd_ok += 1
        if active:
            rnd_active += 1
    amgm = amgm_ok = 0
    for a in range(0, 80):
        for b in range(0, 80):
            amgm += 1
            if 4 * a * b <= (a + b) ** 2:
                amgm_ok += 1
    # Equality/tight cases: m=Ttame, W=m*Twild, Wkang=Ttame+Twild.
    tight = tight_ok = 0
    for m in range(0, 50):
        for Twild in range(0, 50):
            Ttame = m
            W = m * Twild
            Wkang = Ttame + Twild
            ok, active = h1(W, m, Ttame, Twild, Wkang)
            tight += 1
            if ok and active:
                tight_ok += 1
    out = {
        "task": "T-11207",
        "ok": (grid == grid_ok and rnd == rnd_ok and amgm == amgm_ok
               and tight == tight_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": nontrivial,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "amgm_cases_checked": amgm,
        "amgm_cases_passed": amgm_ok,
        "tight_cases_checked": tight,
        "tight_cases_passed": tight_ok,
    }
    print("T-11207 R1143.H1 kangaroo trap-coverage conservation verifier")
    print(f"grid={grid}/{grid_ok} nontrivial={nontrivial} "
          f"random={rnd}/{rnd_ok} amgm={amgm}/{amgm_ok} "
          f"tight={tight}/{tight_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
