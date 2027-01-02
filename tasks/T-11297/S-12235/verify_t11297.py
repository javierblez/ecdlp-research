#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11297 (ECDLP.R1150.H2).

Checks q-OMDL unqueried-challenge work and oracle-overhead conservation:
  hFloor: r <= c*W_grp^2
  hWork:  W_grp + q*C_q <= W_tot
implies
  r + c*(q*C_q)^2 <= c*W_tot^2
  r <= c*W_tot^2.
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115002


def check(r, c, q, Cq, Wgrp, Wtot):
    if not (r <= c * Wgrp * Wgrp and Wgrp + q * Cq <= Wtot):
        return True, False
    L = q * Cq
    ok1 = r + c * L * L <= c * Wtot * Wtot
    ok2 = r <= c * Wtot * Wtot
    return bool(ok1 and ok2), True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 3):
        for q in range(0, 4):
            for Cq in range(0, 4):
                for Wgrp in range(0, 5):
                    Wtot = Wgrp + q * Cq
                    for ex in (0, 1, 2):
                        Wt = Wtot + ex
                        maxr = c * Wgrp * Wgrp
                        for r in range(0, maxr + 1):
                            ok, act = check(r, c, q, Cq, Wgrp, Wt)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        q = rng.randint(0, 100)
        Cq = rng.randint(0, 1000)
        Wgrp = rng.randint(0, 1000)
        Wtot = Wgrp + q * Cq + rng.randint(0, 500)
        maxr = c * Wgrp * Wgrp
        r = rng.randint(0, maxr + 20)
        ok, act = check(r, c, q, Cq, Wgrp, Wtot)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    # Identity/absorption checks.
    ids = ids_ok = 0
    for W in (0, 1, 2, 5):
        for L in (0, 1, 3, 7):
            for c in (0, 1, 2, 7):
                ids += 1
                if c * W * W + c * L * L <= c * (W + L) ** 2:
                    ids_ok += 1
                ids += 1
                if c * (W + L) ** 2 == c * W * W + 2 * c * W * L + c * L * L:
                    ids_ok += 1
                ids += 1
                if (W <= W + L):
                    ids_ok += 1
    out = {
        "task": "T-11297",
        "seed": SEED,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "identity_checks": ids,
        "identity_passed": ids_ok,
        "violations": ((grid - grid_ok) + (rnd - rnd_ok) + (ids - ids_ok)),
        "ok": (grid == grid_ok and rnd == rnd_ok and ids == ids_ok
               and grid > 0 and rnd > 0),
    }
    print("T-11297 R1150.H2 q-OMDL work-conservation verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"active_r={rnd_active} identity={ids_ok}/{ids} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
