#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7636 j=0 automorphism fixed-point cardinality."""
import json


def main():
    # (p, b, beta): p=1 mod 3, beta nontrivial cube root, b nonzero.
    cases = [(7, 2, 2), (7, 3, 2), (13, 2, 3), (13, 5, 3),
             (19, 2, 7), (19, 7, 7), (31, 3, 5), (37, 5, 10)]
    violations = 0
    curves_checked = 0
    points_checked = 0
    square_cases = 0
    nonsquare_cases = 0
    for p, b, beta in cases:
        if pow(beta, 3, p) != 1 or beta == 1 or (27 * b * b) % p == 0:
            violations += 1
        pts = [None]
        for x in range(p):
            rhs = (x * x * x + b) % p
            for y in range(p):
                if y * y % p == rhs:
                    pts.append((x, y))
        curves_checked += 1
        fixed = []
        for P in pts:
            points_checked += 1
            if P is None:
                phi = None
            else:
                phi = ((beta * P[0]) % p, P[1])
            if phi == P:
                fixed.append(P)
        ys = [y for y in range(p) if y * y % p == b % p]
        if ys:
            square_cases += 1
            expected = 1 + len(ys)
        else:
            nonsquare_cases += 1
            expected = 1
        if len(fixed) != expected:
            violations += 1
        for P in fixed:
            if P is not None and P[0] != 0:
                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "points_checked": points_checked,
        "square_b_cases": square_cases,
        "nonsquare_b_cases": nonsquare_cases,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
