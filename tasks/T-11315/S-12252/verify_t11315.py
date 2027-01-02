#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11315 (ECDLP.R1152.H2).

Checks M-processor parallel rho elapsed-time vs total-work conservation:
  hFloor: r <= c*(M*T)^2
  hWork:  M*T + M*D <= W_tot
implies
  r + c*(M*D)^2 <= c*W_tot^2
  r <= c*W_tot^2
  r <= c*M^2*T^2.
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115202


def check(r, c, M, T, D, Wtot):
    if not (r <= c * (M * T) ** 2 and M * T + M * D <= Wtot):
        return True, False
    ok1 = r + c * (M * D) ** 2 <= c * Wtot * Wtot
    ok2 = r <= c * Wtot * Wtot
    ok3 = r <= c * M * M * T * T
    return bool(ok1 and ok2 and ok3), True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 3):
        for M in range(0, 4):
            for T in range(0, 4):
                for D in range(0, 3):
                    Wtot = M * T + M * D
                    for ex in (0, 1):
                        Wt = Wtot + ex
                        maxr = c * (M * T) ** 2
                        for r in range(0, maxr + 1):
                            ok, act = check(r, c, M, T, D, Wt)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        M = rng.randint(0, 100)
        T = rng.randint(0, 1000)
        D = rng.randint(0, 500)
        Wt = M * T + M * D + rng.randint(0, 500)
        maxr = c * (M * T) ** 2
        r = rng.randint(0, maxr + 10)
        ok, act = check(r, c, M, T, D, Wt)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    col = col_ok = 0
    for M in range(0, 8):
        for T in range(0, 8):
            for D in range(0, 8):
                X = M * T
                Y = M * D
                col += 1
                if X * X + Y * Y <= (X + Y) ** 2:
                    col_ok += 1
                col += 1
                if (X + Y) ** 2 == X * X + 2 * X * Y + Y * Y:
                    col_ok += 1
    ids = ids_ok = 0
    for M in range(0, 8):
        for T in range(0, 8):
            for c in range(0, 8):
                ids += 1
                if c * (M * T) ** 2 == c * M * M * T * T:
                    ids_ok += 1
                ids += 1
                if c * (M * T) ** 2 + c * (M * T) ** 2 <= c * (2 * M * T) ** 2:
                    ids_ok += 1
    out = {
        "task": "T-11315",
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
        "ok": (grid == grid_ok and rnd == rnd_ok and col == col_ok
               and ids == ids_ok and grid > 0 and rnd > 0),
    }
    print("T-11315 R1152.H2 parallel rho elapsed-time/work verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"active_r={rnd_active} collapse={col}/{col_ok} "
          f"identity={ids_ok}/{ids} violations={out['violations']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
