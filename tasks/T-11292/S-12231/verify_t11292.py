#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11292 (ECDLP.R1041.H2).

Checks G6-quotient Okamoto forking-rewinding work conservation:
  hFloor: r-1 <= 6*c*W_dl^2
  hWork:  W_dl <= 2*K*W_ok + C_ext
  hCext:  C_ext <= 2*K*W_ok
implies
  r-1 <= 6*c*(2*K*W_ok + C_ext)^2
  r-1 <= 96*c*K^2*W_ok^2.

Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 104102


def check(r, c, K, Wok, Cext, Wdl):
    rn = r - 1 if r >= 1 else 0
    if not (rn <= 6 * c * Wdl * Wdl
            and Wdl <= 2 * K * Wok + Cext
            and Cext <= 2 * K * Wok):
        return True, False
    ok1 = rn <= 6 * c * (2 * K * Wok + Cext) ** 2
    ok2 = rn <= 96 * c * K * K * Wok * Wok
    return bool(ok1 and ok2), True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 3):
        for K in range(0, 3):
            for Wok in range(0, 5):
                for Cext in range(0, 2 * K * Wok + 3):
                    base = 2 * K * Wok + Cext
                    for ex in (0, 1):
                        Wdl = base + ex
                        maxfloor = 6 * c * Wdl * Wdl
                        for r in range(0, maxfloor + 2):
                            ok, act = check(r, c, K, Wok, Cext, Wdl)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        K = rng.randint(0, 500)
        Wok = rng.randint(0, 1000)
        bound = 2 * K * Wok
        Cext = rng.randint(0, bound + 100)
        if rng.random() < 0.7:
            Cext = rng.randint(0, bound) if bound > 0 else 0
        Wdl = rng.randint(0, 2 * K * Wok + Cext + 10)
        maxfloor = 6 * c * Wdl * Wdl
        r = rng.randint(0, maxfloor + 5)
        ok, act = check(r, c, K, Wok, Cext, Wdl)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    # Collapse grid: C_ext <= 2K Wok => 2K Wok + C_ext <= 4K Wok.
    col = col_ok = 0
    for c in range(0, 4):
        for K in range(0, 8):
            for W in range(0, 8):
                for C in range(0, 2 * K * W + 3):
                    if C <= 2 * K * W:
                        col += 1
                        if (2 * K * W + C) <= 4 * K * W:
                            col_ok += 1
                        col += 1
                        if 6 * c * (4 * K * W) ** 2 == 96 * c * K * K * W * W:
                            col_ok += 1
    # Identity checks.
    ids = ids_ok = 0
    for c in (0, 1, 2, 3, 7):
        for K in (1, 2, 3, 5):
            for W in (1, 2, 5):
                ids += 1
                if 6 * c * (4 * K * W) ** 2 == 96 * c * K * K * W * W:
                    ids_ok += 1
                ids += 1
                if (2 * K * W + 2 * K * W) == 4 * K * W:
                    ids_ok += 1
                ids += 1
                if math.isqrt(4 * K * 4 * K) >= 4 * K:
                    ids_ok += 1
    out = {
        "task": "T-11292",
        "seed": SEED,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "collapse_checks": col,
        "collapse_passed": col_ok,
        "identity_checks": ids,
        "identity_passed": ids_ok,
        "violations": ((grid - grid_ok) + (rnd - rnd_ok) +
                       (col - col_ok) + (ids - ids_ok)),
        "ok": (grid == grid_ok and rnd == rnd_ok and
               col == col_ok and ids == ids_ok and grid > 0 and rnd > 0),
    }
    print("T-11292 R1041.H2 Okamoto forking-rewinding work verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"active_r={rnd_active} collapse={col}/{col_ok} "
          f"identity={ids_ok}/{ids} violations={out['violations']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
