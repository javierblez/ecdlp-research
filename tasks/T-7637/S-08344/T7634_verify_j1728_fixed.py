#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7634 j=1728 quartic automorphism fixed points."""
import json


def main():
    cases = [(5, 1, 2), (13, 1, 5), (17, 1, 4), (29, 1, 12), (37, 1, 6)]
    violations = 0
    curves_checked = 0
    points_checked = 0
    for p, a, i in cases:
        if (i * i + 1) % p != 0 or i % p == 1 or (2 % p) == 0 or a % p == 0:
            violations += 1
        pts = [None]
        for x in range(p):
            rhs = (x * x * x + a * x) % p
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
                phi = ((-P[0]) % p, (i * P[1]) % p)
            if phi == P:
                fixed.append(P)
        expected = {None, (0, 0)}
        if set(fixed) != expected or len(fixed) != 2:
            violations += 1
        for P in pts:
            if P is None:
                continue
            x, y = P
            is_fixed = ((-x) % p == x and (i * y) % p == y)
            if is_fixed != (x == 0 and y == 0):
                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "points_checked": points_checked,
        "fixed_points_per_curve": 2,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
