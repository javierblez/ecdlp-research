#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7633 j=1728 quartic automorphism additive equivalence."""
import json


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def main():
    cases = [(5, 1, 2), (13, 1, 5), (17, 1, 4), (29, 1, 12), (37, 1, 6)]
    violations = 0
    curves_checked = 0
    point_checks = 0
    pair_checks = 0
    for p, a, i in cases:
        if (i * i + 1) % p != 0 or a % p == 0:
            violations += 1
        pts = []
        for x in range(p):
            rhs = (x * x * x + a * x) % p
            for y in range(p):
                if y * y % p == rhs:
                    pts.append((x, y))
        curves_checked += 1
        def phi(P):
            if P is None:
                return None
            return ((-P[0]) % p, (i * P[1]) % p)
        for P in pts:
            point_checks += 1
            if phi(phi(P)) != neg(P, p):
                violations += 1
            if phi(phi(phi(phi(P)))) != P:
                violations += 1
            for Q in pts:
                if add(phi(P), phi(Q), p, a) != phi(add(P, Q, p, a)):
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
