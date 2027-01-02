#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11224 (ECDLP.R1039.H2)."""
import json
import random


def h2(r, c, Wtot, Wbind, Cext, K):
    rm1 = r - 1 if r >= 1 else 0
    if not (rm1 <= 6 * c * Wtot * Wtot
            and Wtot <= K * Wbind + Cext):
        return True, False
    gen = rm1 <= 6 * c * (K * Wbind + Cext) ** 2
    col = True
    if Cext <= K * Wbind:
        col = rm1 <= 24 * c * K * K * Wbind * Wbind
    return gen and col, True


def main():
    grid = grid_ok = active = 0
    for r in range(0, 41):
        for c in range(0, 4):
            for Wbind in range(0, 5):
                for K in range(0, 4):
                    for Cext in range(0, 5):
                        for ex in (0, 1, 2):
                            Wtot = K * Wbind + Cext + ex
                            ok, act = h2(r, c, Wtot, Wbind, Cext, K)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(103902)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        Wbind = rng.randint(0, 1000)
        K = rng.randint(0, 1000)
        Cext = rng.randint(0, 2000)
        Wtot = rng.randint(0, K * Wbind + Cext + 10)
        r = rng.randint(0, 6 * c * Wtot * Wtot + 2)
        ok, act = h2(r, c, Wtot, Wbind, Cext, K)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    collapse = collapse_ok = 0
    for c in range(0, 5):
        for K in range(0, 5):
            for W in range(0, 6):
                for Cext in range(0, K * W + 3):
                    if Cext <= K * W:
                        collapse += 1
                        if 6 * c * (K * W + Cext) ** 2 <= 24 * c * K * K * W * W:
                            collapse_ok += 1
    out = {
        "task": "T-11224",
        "ok": (grid == grid_ok and rnd == rnd_ok
               and collapse == collapse_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "collapse_grid_checked": collapse,
        "collapse_grid_passed": collapse_ok,
    }
    print("T-11224 R1039.H2 Pedersen binding-breaker conservation verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"collapse={collapse}/{collapse_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
