#!/usr/bin/env python3
"""Deterministic arithmetic verifier for ECDLP.R1125.H2.

Checks the combined algebraic-plus-linear-algebra floor
    2^(m-1) * F + F^2 <= W_tot
and the conditional high-degree collapse
    r <= (2^(m-1))^2  =>  r <= W_tot^2
on a dense finite grid of natural-number parameter tuples satisfying all model
hypotheses.  Pure Python standard library, fixed deterministic enumeration.
"""

import json


def main():
    cases = 0
    violations = 0
    collapse_cases = 0
    collapse_violations = 0
    tight_cases = 0

    for m in range(2, 11):
        deg = 1 << (m - 1)
        for F in range(1, 9):
            for C_sol in (deg, deg + 1, deg + 3, deg * F + 1):
                for W_rel in (F, F + 1, F + 2, F * C_sol):
                    for W_alg in (C_sol * W_rel, C_sol * W_rel + 1, C_sol * W_rel + 4):
                        for W_LA in (F * F, F * F + 1, F * F + 3):
                            for slack in range(6):
                                W_tot = W_alg + W_LA + slack
                                cases += 1
                                floor = deg * F + F * F
                                if floor > W_tot:
                                    violations += 1
                                if floor == W_tot:
                                    tight_cases += 1
                                for r in (
                                    0,
                                    1,
                                    2,
                                    deg * deg - 1 if deg * deg > 0 else 0,
                                    deg * deg,
                                    deg * deg + 1,
                                    W_tot * W_tot,
                                    W_tot * W_tot + 1,
                                ):
                                    if r < 0:
                                        continue
                                    if r <= deg * deg:
                                        collapse_cases += 1
                                        if r > W_tot * W_tot:
                                            collapse_violations += 1

    ok = violations == 0 and collapse_violations == 0
    result = {
        "ok": ok,
        "checks": cases,
        "floor_violations": violations,
        "collapse_checks": collapse_cases,
        "collapse_violations": collapse_violations,
        "tight_floor_cases": tight_cases,
        "theorem": "ECDLP.R1125.H2",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
