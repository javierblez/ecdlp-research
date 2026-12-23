#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7631 Velu pair-sum X/Y trace identities."""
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
    curves = [(7, 2, 3), (11, 1, 6), (13, 2, 3), (17, 3, 5), (19, 5, 3), (23, 1, 1)]
    violations = 0
    pair_checks = 0
    curves_checked = 0
    for p, a, b in curves:
        if (4 * a ** 3 + 27 * b ** 2) % p == 0:
            violations += 1
        pts = []
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            for y in range(p):
                if y * y % p == rhs:
                    pts.append((x, y))
        curves_checked += 1
        for P in pts:
            for Q in pts:
                x, y = P
                xQ, yQ = Q
                if x == xQ:
                    continue
                S1 = add(P, Q, p, a)
                S2 = add(P, neg(Q, p), p, a)
                if S1 is None or S2 is None:
                    violations += 1
                    continue
                lhs_x = (S1[0] + S2[0]) % p
                rhs_x = (2 * xQ + 2 * (
                    (3 * xQ * xQ + a) * pow((x - xQ) % p, -1, p)
                    + 2 * yQ * yQ * pow((x - xQ) % p, -2, p)
                )) % p
                lhs_y = (S1[1] + S2[1]) % p
                rhs_y = (-2 * y * (
                    (3 * xQ * xQ + a) * pow((x - xQ) % p, -2, p)
                    + 2 * (2 * yQ * yQ) * pow((x - xQ) % p, -3, p)
                )) % p
                pair_checks += 1
                if lhs_x != rhs_x or lhs_y != rhs_y:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "curves_checked": curves_checked,
        "pair_checks": pair_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
