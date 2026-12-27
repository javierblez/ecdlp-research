#!/usr/bin/env python3
"""Independent verifier for the T-9807 deterministic covering-BSGS barrier.

This script is self-written; it does not execute any submitted code.  It checks
the arithmetic implication formalized in Main.lean:

    hypotheses: 0 < m, 0 < g, m <= B, 10*B < r, m*g >= r
    conclusion: m+g >= 2*sqrt(r) >= 0.85*sqrt(r), and g > 10

The sweep uses the minimal covering row count g = ceil(r/m) (plus two extra
rows) for every sub-threshold budget B and column count m, so the tight cases
are included.  A case outside the hypotheses is skipped, not counted as a
violation.
"""

import json
import math
import sys


def check_case(r, B, m, g):
    """Return a list of violations.  Empty means the case satisfies the
    hypotheses and both barrier inequalities (and the budget consequence)."""
    if not (m > 0 and g > 0):
        return ["nonpositive m or g"]
    if not (m <= B):
        return ["budget m<=B violated"]
    if not (10 * B < r):
        return ["sub-threshold 10*B<r violated"]
    if not (m * g >= r):
        return ["coverage m*g>=r violated"]

    work = m + g
    two_sqrt = 2.0 * math.sqrt(r)
    c85 = 0.85 * math.sqrt(r)
    violations = []
    if work + 1e-12 < two_sqrt:
        violations.append(f"work {work} < 2*sqrt(r) {two_sqrt}")
    if work + 1e-12 < c85:
        violations.append(f"work {work} < 0.85*sqrt(r) {c85}")
    if not (g > 10):
        violations.append(f"budget did not force g>10 (g={g})")
    return violations


def main():
    violations = []
    cases = 0
    skipped = 0

    # Structured sweep over sub-threshold budgets and column counts.
    for r in range(2, 801):
        for B in range(1, (r - 1) // 10 + 1):  # 10*B < r
            for m in range(1, min(B, 100) + 1):
                g0 = (r + m - 1) // m  # ceil(r/m), minimal covering
                for g in (g0, g0 + 1, g0 + 2):
                    cases += 1
                    violations.extend(check_case(r, B, m, g))

    # Explicit non-vacuity example used in Main.lean: r=121, B=10, m=10, g=13.
    cases += 1
    violations.extend(check_case(121, 10, 10, 13))

    # A few larger-g sanity checks (work only grows, but check the stated form).
    for (r, B, m, g) in [(121, 10, 10, 500), (997, 99, 50, 20), (1000003, 100000, 1000, 1001)]:
        cases += 1
        violations.extend(check_case(r, B, m, g))

    result = {
        "ok": len(violations) == 0,
        "cases": cases,
        "violation_count": len(violations),
        "violations": violations[:20],
        "example": {
            "r": 121,
            "B": 10,
            "m": 10,
            "g": 13,
            "work": 23,
            "two_sqrt_r": 22.0,
            "c85_sqrt_r": 9.35,
        },
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if not violations else 1


if __name__ == "__main__":
    sys.exit(main())
