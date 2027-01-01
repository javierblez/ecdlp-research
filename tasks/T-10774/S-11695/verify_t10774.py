#!/usr/bin/env python3
"""Deterministic companion verification for T-10774 (ECDLP.R1020.H2).

Checks, with exact integer/rational arithmetic:
  * the unordered query-pair count C(q,2) = q(q-1)/2;
  * the nonidentity G6-orbit count (r-1)/6 for r = 6m + 1;
  * the union-bound implication 1/c <= C(q,2)/N6 -> 3*c*q*(q-1) >= r-1;
  * the quadratic floor 3*c*q*(q-1) >= r-1 -> 3*c*q^2 >= r-1;
  * the Pollard-rho calibration comparison sqrt(6), c = 4/pi, and pi/4 < 1.
Final stdout line is ECDLP_RESULT_JSON: <json> with scalar-only top values.
"""
import json
import math
from fractions import Fraction as F


def main() -> int:
    violations = 0
    pair_cases = 0
    orbit_cases = 0
    union_cases = 0
    floor_cases = 0
    calibration_cases = 0

    # Exact pair-count and orbit-count identities.
    for q in range(0, 301):
        pair_cases += 1
        choose = q * (q - 1) // 2
        if 2 * choose != q * (q - 1):
            violations += 1
        if q % 2 == 0:
            if choose != (q // 2) * (q - 1):
                violations += 1
        else:
            if choose != q * ((q - 1) // 2):
                violations += 1

    for m in range(1, 201):
        r = 6 * m + 1
        orbit_cases += 1
        if (r - 1) // 6 != m or r % 6 != 1:
            violations += 1

    # Union-bound floor and quadratic monotonicity over a deterministic grid.
    for m in range(1, 121):
        r = 6 * m + 1
        n6 = m
        for c in range(1, 11):
            for q in range(0, 201):
                choose = q * (q - 1) // 2
                # 1/c <= C(q,2)/N6  <=>  N6 <= c * C(q,2)
                model_holds = n6 <= c * choose
                floor_holds = 3 * c * q * (q - 1) >= r - 1
                union_cases += 1
                if model_holds != floor_holds:
                    violations += 1
                # Check exact inequality implication, including failures.
                if floor_holds and not (3 * c * q * q >= r - 1):
                    violations += 1
                floor_cases += 1

    # Rational spot checks of the model bound using Fraction.
    for r, c, q in [(7, 1, 1), (13, 1, 3), (31, 2, 4), (103, 3, 12), (1009, 4, 30)]:
        n6 = (r - 1) // 6
        choose = F(q * (q - 1), 2)
        union_bound = choose / n6
        success = F(1, c)
        if (success <= union_bound) != (n6 <= c * choose):
            violations += 1

    # Pollard-rho baseline calibration checks.
    for r in [7, 13, 19, 31, 61, 103, 1009, 10007, 100003]:
        calibration_cases += 1
        full_sq = math.pi * (r - 1) / 2.0
        g6_sq = math.pi * (r - 1) / 12.0
        if abs(full_sq - 6.0 * g6_sq) > 1e-12 * max(1.0, full_sq):
            violations += 1
        if abs(math.sqrt(full_sq) - math.sqrt(6.0) * math.sqrt(g6_sq)) > 1e-12 * max(1.0, math.sqrt(full_sq)):
            violations += 1
        lhs = 3.0 * (4.0 / math.pi) * g6_sq
        if abs(lhs - (r - 1)) > 1e-12 * max(1.0, float(r)):
            violations += 1

    c_rho = 4.0 / math.pi
    success_rho = 1.0 / c_rho
    if not (c_rho >= 1.0 and success_rho < 1.0):
        violations += 1
    if abs(success_rho - math.pi / 4.0) > 1e-15:
        violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10774",
        "pair_cases": pair_cases,
        "orbit_cases": orbit_cases,
        "union_bound_cases": union_cases,
        "floor_cases": floor_cases,
        "calibration_cases": calibration_cases,
        "rho_c": c_rho,
        "rho_success_prob": success_rho,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
