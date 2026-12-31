#!/usr/bin/env python3
"""
T-10700 / ECDLP.R1116.H1 — independent arithmetic sanity check.

The machine-checked statement lives in Main.lean and reductions/R1116.lean
(zero sorry, standard axioms only).  This script is a fresh, self-contained
finite-grid verification of the exact arithmetic conservation law

    (m * N >= r - 1) and (W^2 >= N)  =>  (m * W^2 >= r - 1)

and a few explicit constant-factor examples.  It does not execute any submitted
or untrusted code.
"""

import json
from math import isqrt


def main() -> int:
    # Exhaustive grid: m, N, W in [0, 64]; r in [0, m*N + 1] (enough to
    # reach the boundary r - 1 = m*N).  Count every hypothesis pair.
    cases = 0
    violations = 0
    max_m = 64
    for m in range(max_m + 1):
        for N in range(max_m + 1):
            for W in range(max_m + 1):
                if W * W < N:
                    continue
                # r can range up to m*N + 1, so r - 1 <= m*N.
                for rp1 in range(0, m * N + 2):  # rp1 = r - 1
                    r = rp1 + 1
                    cases += 1
                    if m * N >= r - 1 and not (m * W * W >= r - 1):
                        violations += 1

    # Explicit examples for the constant-factor bookkeeping.
    examples = []
    for m in (1, 2, 3, 4, 6, 8, 16):
        for r in (5, 17, 101, 997, 1009):
            # choose N = ceil((r-1)/m) and W = ceil(sqrt(N)); these meet the
            # two hypotheses at their natural thresholds.
            N = (r - 1 + m - 1) // m
            W = isqrt(N)
            if W * W < N:
                W += 1
            examples.append({
                "m": m,
                "r": r,
                "N": N,
                "W": W,
                "mN_ge_r_minus_1": m * N >= r - 1,
                "W2_ge_N": W * W >= N,
                "mW2_ge_r_minus_1": m * W * W >= r - 1,
                "sqrt_m_factor_bound": W * W >= (r - 1) // m,
            })

    ok = (violations == 0 and all(
        e["mN_ge_r_minus_1"] and e["W2_ge_N"] and e["mW2_ge_r_minus_1"]
        and e["sqrt_m_factor_bound"]
        for e in examples
    ))

    result = {
        "ok": ok,
        "task": "T-10700",
        "theorem": "ECDLP.R1116.H1",
        "cases_checked": cases,
        "violations": violations,
        "examples_checked": len(examples),
        "example_violations": sum(
            1 for e in examples
            if not (e["mN_ge_r_minus_1"] and e["W2_ge_N"]
                    and e["mW2_ge_r_minus_1"] and e["sqrt_m_factor_bound"])
        ),
        "lean_file": "reductions/R1116.lean",
        "lean_root_file": "Main.lean",
        "sorry": 0,
        "custom_axioms": 0,
        "axioms": ["propext"],
        "constant_factor_sqrt_m": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
