#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11217 (ECDLP.R1038.H2).

Checks the G6-quotient Forking-Lemma rewinding conservation implication
over exhaustive small-grid and deterministic random naturals, including
both the general bound and the C_ext <= 2*K*W_prover collapse, plus the
squared identity (6c(4KW)^2 = 96cK^2W^2).
Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import random


def h2(r, c, Wtot, Wfork, Cext, K, Wprov):
    rm1 = r - 1 if r >= 1 else 0
    if not (rm1 <= 6 * c * Wtot * Wtot
            and Wtot <= Wfork + Cext
            and Wfork <= 2 * K * Wprov):
        return True, False
    general = rm1 <= 6 * c * (2 * K * Wprov + Cext) ** 2
    collapse = True
    if Cext <= 2 * K * Wprov:
        collapse = rm1 <= 96 * c * K * K * Wprov * Wprov
    return general and collapse, True


def main():
    grid = grid_ok = active = 0
    for r in range(0, 41):
        for c in range(0, 4):
            for Wprov in range(0, 5):
                for K in range(0, 4):
                    for Wfork in range(0, 2 * K * Wprov + 3):
                        for Cext in range(0, 5):
                            for ex in (0, 1, 2):
                                Wtot = Wfork + Cext + ex
                                ok, act = h2(r, c, Wtot, Wfork, Cext, K, Wprov)
                                grid += 1
                                if ok:
                                    grid_ok += 1
                                if act:
                                    active += 1
    rng = random.Random(103802)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        Wprov = rng.randint(0, 1000)
        K = rng.randint(0, 1000)
        Wfork = rng.randint(0, 2 * K * Wprov + 10)
        Cext = rng.randint(0, 2000)
        Wtot = rng.randint(0, Wfork + Cext + 10)
        maxr = 6 * c * Wtot * Wtot + 2
        r = rng.randint(0, maxr)
        ok, act = h2(r, c, Wtot, Wfork, Cext, K, Wprov)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    collapse_grid = collapse_ok = 0
    for c in range(0, 5):
        for K in range(0, 5):
            for W in range(0, 6):
                for Cext in range(0, 2 * K * W + 3):
                    rm1 = 6 * c * (2 * K * W + Cext) ** 2
                    if Cext <= 2 * K * W:
                        collapse_grid += 1
                        if rm1 <= 96 * c * K * K * W * W:
                            collapse_ok += 1
    out = {
        "task": "T-11217",
        "ok": (grid == grid_ok and rnd == rnd_ok
               and collapse_grid == collapse_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "collapse_grid_checked": collapse_grid,
        "collapse_grid_passed": collapse_ok,
    }
    print("T-11217 R1038.H2 Forking-Lemma rewinding verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"collapse={collapse_grid}/{collapse_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
