#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11237 (ECDLP.R1145.H2).

Pedersen representation-collision work conservation:

  hFloor: r <= c * W_tot^2
  hTot:   W_tot <= K * W_bind + C_ext

  implies
    general: r <= c * (K * W_bind + C_ext)^2
    and if C_ext <= K * W_bind:
      collapse: r <= 4 * c * K^2 * W_bind^2.

Exhaustive grid + deterministic random valid cases + collapse grid +
explicit identities.  Final stdout line: ECDLP_RESULT_JSON: <flat scalar>.
"""
import json
import random


def h2(r, c, K, Wbind, Cext, Wtot):
    if not (r <= c * Wtot * Wtot
            and Wtot <= K * Wbind + Cext):
        return True, False
    general = r <= c * (K * Wbind + Cext) ** 2
    collapse = True
    if Cext <= K * Wbind:
        collapse = r <= 4 * c * K * K * Wbind * Wbind
    return general and collapse, True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 4):
        for K in range(0, 4):
            for Wbind in range(0, 5):
                for Cext in range(0, 5):
                    base = K * Wbind + Cext
                    for ex in (0, 1, 2):
                        Wtot = base + ex
                        maxr = c * Wtot * Wtot
                        for r in range(0, maxr + 1):
                            ok, act = h2(r, c, K, Wbind, Cext, Wtot)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(114502)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        K = rng.randint(0, 1000)
        Wbind = rng.randint(0, 1000)
        Cext = rng.randint(0, 2000)
        base = K * Wbind + Cext
        Wtot = rng.randint(0, base + 10)
        maxr = c * Wtot * Wtot
        r = rng.randint(0, maxr + 5) if maxr >= 0 else 0
        ok, act = h2(r, c, K, Wbind, Cext, Wtot)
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
                        if (c * (K * W + Cext) ** 2
                                <= 4 * c * K * K * W * W):
                            collapse_ok += 1
    identity = identity_ok = 0
    for K in (0, 1, 2, 3, 7, 19):
        for W in (0, 1, 2, 5, 11):
            for Cext in (0, 1, 2, 7, 23):
                identity += 1
                if Cext <= K * W:
                    lhs = K * W + Cext
                    condition = lhs <= 2 * K * W
                else:
                    condition = True
                if condition:
                    identity_ok += 1
    out = {
        "task": "T-11237",
        "ok": (grid == grid_ok and rnd == rnd_ok
               and collapse == collapse_ok and identity == identity_ok),
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "collapse_grid_checked": collapse,
        "collapse_grid_passed": collapse_ok,
        "identity_checks": identity,
        "identity_passed": identity_ok,
        "violations": (grid - grid_ok) + (rnd - rnd_ok)
        + (collapse - collapse_ok) + (identity - identity_ok),
    }
    print("T-11237 R1145.H2 Pedersen representation-collision conservation")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"collapse={collapse}/{collapse_ok} identity={identity_ok}/"
          f"{identity} violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
