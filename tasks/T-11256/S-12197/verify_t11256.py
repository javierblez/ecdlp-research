#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11256 (ECDLP.R1040.H2).

Checks G6-quotient ECDSA nonce-collision work conservation:

  hFloor: r - 1 <= 6 * c * W_ecdlp^2
  hTot:   W_ecdlp <= K * W_col + C_ext

  implies
    general: r - 1 <= 6 * c * (K * W_col + C_ext)^2
    and if C_ext <= K * W_col:
      collapse: r - 1 <= 24 * c * K^2 * W_col^2.

Also checks the calibrated order-6 sqrt(6) baseline scaling form
(2K W_col replacement yields the factor-4 collapse with quotient factor 6).
Pure stdlib, deterministic, flat timing-free scalar JSON on final line.
"""
import json
import math
import random

SEED = 104002


def nat_sub1(x):
    return x - 1 if x >= 1 else 0


def h2(r, c, K, Wcol, Cext, Wecdlp):
    rn = nat_sub1(r)
    if not (rn <= 6 * c * Wecdlp * Wecdlp
            and Wecdlp <= K * Wcol + Cext):
        return True, False
    general = rn <= 6 * c * (K * Wcol + Cext) ** 2
    collapse = True
    if Cext <= K * Wcol:
        collapse = rn <= 24 * c * K * K * Wcol * Wcol
    return general and collapse, True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 4):
        for K in range(0, 4):
            for Wcol in range(0, 5):
                for Cext in range(0, 5):
                    base = K * Wcol + Cext
                    for ex in (0, 1, 2):
                        Wecdlp = base + ex
                        maxfloor = 6 * c * Wecdlp * Wecdlp
                        for r in range(0, maxfloor + 2):
                            ok, act = h2(r, c, K, Wcol, Cext, Wecdlp)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        K = rng.randint(0, 1000)
        Wcol = rng.randint(0, 1000)
        Cext = rng.randint(0, 2000)
        base = K * Wcol + Cext
        Wecdlp = rng.randint(0, base + 10)
        maxfloor = 6 * c * Wecdlp * Wecdlp
        r = rng.randint(0, maxfloor + 5)
        ok, act = h2(r, c, K, Wcol, Cext, Wecdlp)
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
                        if (6 * c * (K * W + Cext) ** 2
                                <= 24 * c * K * K * W * W):
                            collapse_ok += 1
    identity = identity_ok = 0
    for c in (0, 1, 2, 3, 7, 19):
        for K in (0, 1, 2, 3, 5):
            for W in (0, 1, 2, 5, 11):
                for Cext in (0, 1, 2, 7, 23):
                    identity += 1
                    if Cext <= K * W:
                        lhs = 6 * c * (K * W + Cext) ** 2
                        rhs = 24 * c * K * K * W * W
                        if lhs <= rhs:
                            identity_ok += 1
                    else:
                        identity_ok += 1
    # Calibrated sqrt(6) order-6 baseline scale checks for single-call K=1,
    # C_ext=0: r-1 <= 24 c W_col^2 implies W_col >= sqrt((r-1)/(24c)).
    base_checks = base_ok = 0
    for c in range(1, 7):
        for W in range(1, 12):
            rn = 24 * c * W * W
            # W is exactly at the calibrated collapse boundary.
            base_checks += 1
            if W >= math.sqrt(rn / (24 * c)) - 1e-12:
                base_ok += 1
            base_checks += 1
            if rn <= 6 * c * (2 * W) ** 2:
                base_ok += 1
    out = {
        "task": "T-11256",
        "seed": SEED,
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
        "calibrated_sqrt6_baseline_checks": base_checks,
        "calibrated_sqrt6_baseline_violations": base_checks - base_ok,
        "violations": ((grid - grid_ok) + (rnd - rnd_ok) +
                       (collapse - collapse_ok) +
                       (identity - identity_ok) +
                       (base_checks - base_ok)),
        "ok": (grid == grid_ok and rnd == rnd_ok and
               collapse == collapse_ok and identity == identity_ok and
               base_checks == base_ok),
    }
    print("T-11256 R1040.H2 G6-quotient ECDSA work conservation verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"collapse={collapse}/{collapse_ok} identity={identity_ok}/"
          f"{identity} baseline={base_ok}/{base_checks} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
