#!/usr/bin/env python3
"""Deterministic finite check of the R1119.H2 Nat inequality system.

Enumerates a bounded grid of parameter tuples satisfying the stated
hypotheses and verifies every conclusion of ECDLP.R1119.H2, plus the
exact AM-GM identity used in the Lean proof. Prints a compact JSON object
on the final stdout line.
"""
import json


def check() -> dict:
    cases = 0
    amgm_cases = 0
    for a in range(0, 33):
        for b in range(0, 33):
            assert 2 * a * b <= a * a + b * b
            assert 4 * a * b <= (a + b) ** 2
            amgm_cases += 1

    for ell in range(1, 7):
        for m in range(1, 7):
            for t in range(1, 7):
                cov = ell * m * t
                for r in range(1, cov + 1):
                    # Minimal choices and several slack choices for storage/work.
                    for s_slack in (0, 1, 3):
                        S = ell * m + s_slack
                        for pre_slack in (0, 2):
                            Wpre = cov + pre_slack
                            for ton_slack in (0, 1, 4):
                                Ton = ell * t + ton_slack
                                Wtot = Wpre + Ton
                                assert r <= Wpre
                                assert r <= Wtot
                                assert r <= ell * r
                                assert ell * r <= S * Ton
                                assert r <= S * Ton
                                assert 4 * r <= (S + Ton) ** 2
                                # Report distinguishes Wpre from storage and online work.
                                assert Wpre >= cov and S >= ell * m and Ton >= ell * t
                                cases += 1

    return {
        "ok": True,
        "amgm_grid_checks": amgm_cases,
        "hypothesis_grid_checks": cases,
        "clauses": [
            "r <= Wpre",
            "r <= Wtot",
            "r <= ell*r",
            "ell*r <= S*Ton",
            "r <= S*Ton",
            "4*r <= (S+Ton)^2",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
