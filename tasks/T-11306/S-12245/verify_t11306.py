#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11306 (ECDLP.R1151.H2).

Checks Maurer auxiliary-curve query/CDH work conservation:
  hFloor: r <= c*W_tot^2
  hWork:  W_tot <= Q_cdh*W_cdh + W_aux
implies
  r <= c*(Q_cdh*W_cdh + W_aux)^2
  and if W_aux <= Q_cdh*W_cdh: r <= 4*c*(Q_cdh*W_cdh)^2.
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115102


def check(r, c, Qcdh, Wcdh, Waux, Wtot):
    if not (r <= c * Wtot * Wtot and Wtot <= Qcdh * Wcdh + Waux):
        return True, False
    ok1 = r <= c * (Qcdh * Wcdh + Waux) ** 2
    ok2 = True
    if Waux <= Qcdh * Wcdh:
        ok2 = r <= 4 * c * (Qcdh * Wcdh) ** 2
    return bool(ok1 and ok2), True


def main():
    grid = grid_ok = active = 0
    for c in range(0, 3):
        for Q in range(0, 4):
            for Wc in range(0, 4):
                for Waux in range(0, 5):
                    base = Q * Wc + Waux
                    for ex in (0, 1):
                        Wt = base + ex
                        maxr = c * Wt * Wt
                        for r in range(0, maxr + 1):
                            ok, act = check(r, c, Q, Wc, Waux, Wt)
                            grid += 1
                            if ok:
                                grid_ok += 1
                            if act:
                                active += 1
    rng = random.Random(SEED)
    rnd = rnd_ok = rnd_active = 0
    for _ in range(5000):
        c = rng.randint(0, 1000)
        Q = rng.randint(0, 100)
        Wc = rng.randint(0, 1000)
        Waux = rng.randint(0, 5000)
        if rng.random() < 0.6 and Q * Wc > 0:
            Waux = rng.randint(0, Q * Wc)
        Wtot = rng.randint(0, Q * Wc + Waux + 20)
        maxr = c * Wtot * Wtot
        r = rng.randint(0, maxr + 10)
        ok, act = check(r, c, Q, Wc, Waux, Wtot)
        rnd += 1
        if ok:
            rnd_ok += 1
        if act:
            rnd_active += 1
    collapse = collapse_ok = 0
    for Q in range(0, 8):
        for W in range(0, 8):
            for A in range(0, Q * W + 3):
                if A <= Q * W:
                    collapse += 1
                    if (Q * W + A) <= 2 * (Q * W):
                        collapse_ok += 1
                    collapse += 1
                    if 1 * (2 * (Q * W)) ** 2 == 4 * (Q * W) ** 2:
                        collapse_ok += 1
    identities = identities_ok = 0
    for c in (0, 1, 2, 7):
        for L in (0, 1, 3, 7):
            for A in (0, 1, 3, 7):
                identities += 1
                if c * (L + A) ** 2 == c * (L * L + 2 * L * A + A * A):
                    identities_ok += 1
                identities += 1
                if c * L * L + c * L * L <= c * (L + L) ** 2:
                    identities_ok += 1
    out = {
        "task": "T-11306",
        "seed": SEED,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "grid_nontrivial_cases": active,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
        "random_nontrivial_cases": rnd_active,
        "collapse_checks": collapse,
        "collapse_passed": collapse_ok,
        "identity_checks": identities,
        "identity_passed": identities_ok,
        "violations": ((grid - grid_ok) + (rnd - rnd_ok) +
                       (collapse - collapse_ok) + (identities - identities_ok)),
        "ok": (grid == grid_ok and rnd == rnd_ok and
               collapse == collapse_ok and identities == identities_ok and
               grid > 0 and rnd > 0),
    }
    print("T-11306 R1151.H2 Maurer auxiliary-curve work-conservation verifier")
    print(f"grid={grid}/{grid_ok} active={active} random={rnd}/{rnd_ok} "
          f"active_r={rnd_active} collapse={collapse}/{collapse_ok} "
          f"identity={identities_ok}/{identities} violations={out['violations']} "
          f"ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
