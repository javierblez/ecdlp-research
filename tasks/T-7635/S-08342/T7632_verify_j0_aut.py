#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7632 j=0 cubic automorphism additive equivalence."""
import json


def add(P, Q, p, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main():
    # Synthetic small nonsingular j=0 curves with p = 1 mod 3 and nontrivial beta.
    cases = [(7, 3, 2), (13, 2, 3), (19, 2, 7), (31, 3, 5), (37, 5, 10)]
    violations = 0
    curves_checked = 0
    point_checks = 0
    pair_checks = 0
    for p, b, beta in cases:
        if pow(beta, 3, p) != 1 or beta == 1:
            violations += 1
        pts = []
        for x in range(p):
            rhs = (x * x * x + b) % p
            for y in range(p):
                if y * y % p == rhs:
                    pts.append((x, y))
        curves_checked += 1
        def phi(P):
            if P is None:
                return None
            return ((beta * P[0]) % p, P[1])
        for P in pts:
            point_checks += 1
            if phi(phi(phi(P))) != P:
                violations += 1
            for Q in pts:
                if add(phi(P), phi(Q), p, b) != phi(add(P, Q, p, b)):
                    violations += 1
                pair_checks += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "point_checks": point_checks,
        "pair_checks": pair_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
