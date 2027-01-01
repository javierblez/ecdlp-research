#!/usr/bin/env python3
"""Deterministic verifier for the optimality of the 27/4 constant in R1125 cubic floor.

This script verifies two claims:
1. For C=7, the tuple (F=1, T_rel=2, W_rel=2, W_LA=1, W_tot=3, r=2) satisfies
   all H1 hypotheses but violates 7*r^2 <= W_tot^3.
2. The parametrized family T_rel=2F, r=2*F^3, W_tot=3*F^2 (with W_rel=2*F^2, W_LA=F^2)
   gives W_tot^3/r^2 = 27/4 for F in 1..50.
"""

import json
import sys


def h1_hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r):
    """Check all H1 hypotheses from ECDLP.R1125.H1."""
    return (
        F >= 1 and
        r <= T_rel * F * F and
        F * T_rel <= W_rel and
        F * F <= W_LA and
        W_rel + W_LA <= W_tot
    )


def check_cubic_floor(F, T_rel, W_rel, W_LA, W_tot, r):
    """Check both conclusions of the cubic floor."""
    return (
        27 * r * r <= 4 * W_tot ** 3 and
        r <= W_tot * W_tot
    )


def main():
    violations = 0
    results = {}

    # ============================================================
    # PART 1: Counterexample for C=7
    # ============================================================
    print("=" * 60)
    print("PART 1: Counterexample for C=7")
    print("=" * 60)

    F = 1
    T_rel = 2
    r = 2
    W_tot = 3
    W_rel = 2  # F * T_rel = 2
    W_LA = 1   # F^2 = 1

    print(f"Parameters: F={F}, T_rel={T_rel}, r={r}, W_tot={W_tot}")
    print(f"  W_rel={W_rel} (F*T_rel={F*T_rel}), W_LA={W_LA} (F^2={F*F})")

    # Check H1 hypotheses
    hypotheses_ok = h1_hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r)
    print(f"H1 hypotheses satisfied: {hypotheses_ok}")

    if not hypotheses_ok:
        print("ERROR: H1 hypotheses not satisfied!")
        violations += 1

    # Check cubic floor (27/4 constant)
    cubic_floor_ok = check_cubic_floor(F, T_rel, W_rel, W_LA, W_tot, r)
    print(f"Cubic floor (27*r^2 <= 4*W_tot^3): {cubic_floor_ok}")
    print(f"  27*r^2 = {27*r*r}, 4*W_tot^3 = {4*W_tot**3}")

    # Check C=7 violation
    C = 7
    c_violation = C * r * r <= W_tot ** 3
    print(f"C={C} check (C*r^2 <= W_tot^3): {c_violation}")
    print(f"  C*r^2 = {C*r*r}, W_tot^3 = {W_tot**3}")
    print(f"  VIOLATES C=7 bound: {not c_violation}")

    if c_violation:
        print("ERROR: Should violate C=7 bound!")
        violations += 1

    results["part1"] = {
        "F": F,
        "T_rel": T_rel,
        "r": r,
        "W_tot": W_tot,
        "W_rel": W_rel,
        "W_LA": W_LA,
        "hypotheses_satisfied": hypotheses_ok,
        "cubic_floor_holds": cubic_floor_ok,
        "c7_violated": not c_violation,
        "c7_value": C * r * r,
        "w_tot_cubed": W_tot ** 3,
    }

    # ============================================================
    # PART 2: Parametrized family for F=1..50
    # ============================================================
    print()
    print("=" * 60)
    print("PART 2: Parametrized family T_rel=2F, r=2*F^3, W_tot=3*F^2")
    print("=" * 60)

    family_results = []
    all_ok = True

    for F in range(1, 51):
        T_rel = 2 * F
        r = 2 * F ** 3
        W_tot = 3 * F ** 2
        W_rel = 2 * F ** 2  # F * T_rel = F * 2F = 2F^2
        W_LA = F ** 2       # F^2

        # Check H1 hypotheses
        hyp_ok = h1_hypotheses_hold(F, T_rel, W_rel, W_LA, W_tot, r)

        # Check cubic floor
        cubic_ok = check_cubic_floor(F, T_rel, W_rel, W_LA, W_tot, r)

        # Compute ratio W_tot^3 / r^2
        w_tot_cubed = W_tot ** 3
        r_squared = r ** 2
        ratio_num = w_tot_cubed
        ratio_den = r_squared
        ratio_float = w_tot_cubed / r_squared
        expected_ratio = 27 / 4

        ratio_exact = (ratio_num == 27 * F**6 and ratio_den == 4 * F**6)
        ratio_matches = abs(ratio_float - expected_ratio) < 1e-10

        if not (hyp_ok and cubic_ok and ratio_matches):
            all_ok = False
            print(f"  F={F:2d}: HYP={hyp_ok}, CUBIC={cubic_ok}, RATIO={ratio_float:.6f} (expected {expected_ratio})")

        family_results.append({
            "F": F,
            "T_rel": T_rel,
            "r": r,
            "W_tot": W_tot,
            "W_rel": W_rel,
            "W_LA": W_LA,
            "hypotheses_ok": hyp_ok,
            "cubic_floor_ok": cubic_ok,
            "w_tot_cubed": w_tot_cubed,
            "r_squared": r_squared,
            "ratio": ratio_float,
            "ratio_exact_27_over_4": ratio_matches,
        })

    print(f"All F=1..50 verified: {all_ok}")
    results["part2"] = {
        "all_verified": all_ok,
        "family": family_results,
    }

    # ============================================================
    # Summary
    # ============================================================
    print()
    print("=" * 60)
    print("SUMMARY")
    print("=" * 60)
    overall_ok = violations == 0 and all_ok
    print(f"Overall verification: {'PASS' if overall_ok else 'FAIL'}")

    result = {
        "ok": overall_ok,
        "part1": results["part1"],
        "part2": results["part2"],
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if overall_ok else 1


if __name__ == "__main__":
    sys.exit(main())