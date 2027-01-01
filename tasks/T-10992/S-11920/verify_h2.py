#!/usr/bin/env python3
"""Deterministic pure-Python arithmetic verifier for ECDLP.R1128.H2.

Checks the Teske k-adding walk precomputation & mixing-defect conservation
inequalities over an exhaustive small-tuple grid:

    for k >= 3, c >= 1, r <= c * W_walk^2, k + W_walk <= W_Teske:
        c * k^2 + r <= c * W_Teske^2          (precomputation-inclusive)
        9 * c + r <= c * W_Teske^2            (k = 3 specialization)
        r <= c * W_Teske^2                    (plain sqrt(r) floor)

Prints a compact JSON object on the final stdout line.
"""

from __future__ import annotations

import json
import sys


def check_grid(k_max: int, c_max: int, w_max: int) -> dict:
    """Brute-force every admissible tuple within the small bounds."""
    checked = 0
    violations: list[str] = []
    for k in range(3, k_max + 1):
        for c in range(1, c_max + 1):
            for w in range(0, w_max + 1):
                w_teske_min = k + w
                for w_teske in range(w_teske_min, w_teske_min + 4):
                    r_max = c * w * w
                    for r in range(0, r_max + 1):
                        checked += 1
                        lhs1 = c * k * k + r
                        rhs1 = c * w_teske * w_teske
                        lhs2 = 9 * c + r
                        rhs2 = c * w_teske * w_teske
                        lhs3 = r
                        rhs3 = c * w_teske * w_teske
                        if lhs1 > rhs1:
                            violations.append(
                                f"c*k^2+r <= c*W_Teske^2 failed: k={k} c={c} r={r} "
                                f"W_walk={w} W_Teske={w_teske}: {lhs1} > {rhs1}"
                            )
                        if lhs2 > rhs2:
                            violations.append(
                                f"9*c+r <= c*W_Teske^2 failed: k={k} c={c} r={r} "
                                f"W_walk={w} W_Teske={w_teske}: {lhs2} > {rhs2}"
                            )
                        if lhs3 > rhs3:
                            violations.append(
                                f"r <= c*W_Teske^2 failed: k={k} c={c} r={r} "
                                f"W_walk={w} W_Teske={w_teske}: {lhs3} > {rhs3}"
                            )
    return {
        "checked": checked,
        "violations": violations,
        "ok": len(violations) == 0,
    }


def main() -> int:
    # Exhaustive small-tuple arithmetic verification: k in [3,12], c in [1,10],
    # W_walk in [0,8], W_Teske in [k+W_walk, k+W_walk+3], r in [0, c*W_walk^2].
    result = check_grid(k_max=12, c_max=10, w_max=8)
    print(f"ECDLP_RESULT_JSON: {json.dumps(result)}")
    if not result["ok"]:
        for v in violations_if_any(result):
            print(v, file=sys.stderr)
        return 1
    return 0


def violations_if_any(result: dict) -> list[str]:
    return result.get("violations", [])


if __name__ == "__main__":
    sys.exit(main())
