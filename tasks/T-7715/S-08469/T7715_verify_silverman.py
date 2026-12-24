#!/usr/bin/env python3
"""Pure-stdlib verifier for Silverman doubling Bezout/gcd/height bounds (T-7715)."""
import json
import math
from fractions import Fraction


def dblF(a, b, X, Z):
    return X ** 4 - 2 * a * X ** 2 * Z ** 2 - 8 * b * X * Z ** 3 + a ** 2 * Z ** 4


def dblG(a, b, X, Z):
    return 4 * Z * (X ** 3 + a * X * Z ** 2 + b * Z ** 3)


def Delta0(a, b):
    return 4 * a ** 3 + 27 * b ** 2


def A1(a, X, Z):
    return 12 * X ** 2 * Z + 16 * a * Z ** 3


def B1(a, b, X, Z):
    return -3 * X ** 3 + 5 * a * X * Z ** 2 + 27 * b * Z ** 3


def A2(a, b, X, Z):
    return 4 * (
        4 * X ** 3 * a ** 3 + 27 * X ** 3 * b ** 2 - X ** 2 * Z * a ** 2 * b
        + 3 * X * Z ** 2 * a ** 4 + 22 * X * Z ** 2 * a * b ** 2
        + 3 * Z ** 3 * a ** 3 * b + 24 * Z ** 3 * b ** 3
    )


def B2(a, b, X, Z):
    return (
        X ** 3 * a ** 2 * b + 5 * X ** 2 * Z * a ** 4 + 32 * X ** 2 * Z * a * b ** 2
        + 26 * X * Z ** 2 * a ** 3 * b + 192 * X * Z ** 2 * b ** 3
        - 3 * Z ** 3 * a ** 5 - 24 * Z ** 3 * a ** 2 * b ** 2
    )


def main():
    violations = 0
    bezout_checks = 0
    for a in range(-2, 3):
        for b in range(-2, 3):
            for X in range(-2, 3):
                for Z in range(-2, 3):
                    F = dblF(a, b, X, Z)
                    G = dblG(a, b, X, Z)
                    D = Delta0(a, b)
                    bezout_checks += 2
                    if A1(a, X, Z) * F + B1(a, b, X, Z) * G != 4 * D * Z ** 7:
                        violations += 1
                    if A2(a, b, X, Z) * F + B2(a, b, X, Z) * G != 4 * D * X ** 7:
                        violations += 1

    # Four elliptic curves over Q with rational points (p,q), including q != 1.
    curves = [
        (0, 1, [(-1, 1, 0, 1), (0, 1, 1, 1), (2, 1, 3, 1), (0, 1, -1, 1), (2, 1, -3, 1)]),
        (0, -2, [(3, 1, 5, 1), (3, 1, -5, 1), (129, 100, -383, 1000)]),
        (2, 1, [(0, 1, 1, 1), (1, 1, 2, 1), (1, 1, -2, 1), (-7, 16, 13, 64)]),
        (-1, 1, [(0, 1, 1, 1), (1, 1, 1, 1), (3, 1, 5, 1), (1, 4, -7, 8)]),
    ]
    curves_checked = 0
    rational_points_checked = 0
    gcd_checks = 0
    height_bound_checks = 0
    log_bound_checks = 0
    for a, b, pts in curves:
        D = Delta0(a, b)
        if D == 0:
            violations += 1
            continue
        curves_checked += 1
        L = 1 + abs(a) + abs(b)
        C_up = 12 * L ** 5
        C_low = 1401 * L ** 5
        for p, q, yp, yq in pts:
            if math.gcd(abs(p), abs(q)) != 1 or (p == 0 and q == 0):
                violations += 1
                continue
            rational_points_checked += 1
            xrat = Fraction(p, q)
            yrat = Fraction(yp, yq)
            if yrat * yrat != xrat ** 3 + a * xrat + b:
                violations += 1
            Fv = dblF(a, b, p, q)
            Gv = dblG(a, b, p, q)
            g = math.gcd(abs(Fv), abs(Gv))
            gcd_checks += 1
            if g <= 0 or (4 * D) % g != 0:
                violations += 1
            H = max(abs(p), abs(q))
            H2 = Fraction(max(abs(Fv), abs(Gv)), g)
            height_bound_checks += 1
            if Fraction(H ** 4) > C_low * H2:
                violations += 1
            if H2 > C_up * H ** 4:
                violations += 1
            log_bound_checks += 1
            lhs = abs(math.log(float(H2)) - 4 * math.log(float(H)))
            rhs = math.log(max(C_up, C_low))
            if lhs > rhs + 1e-9:
                violations += 1
        # Also check gcd divisibility on a deterministic coprime grid.
        for p in range(-6, 7):
            for q in range(-4, 5):
                if p == 0 and q == 0:
                    continue
                if math.gcd(abs(p), abs(q)) != 1:
                    continue
                Fv = dblF(a, b, p, q)
                Gv = dblG(a, b, p, q)
                g = math.gcd(abs(Fv), abs(Gv))
                gcd_checks += 1
                if g <= 0 or (4 * D) % g != 0:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "bezout_identity_checks": bezout_checks,
        "curves_checked": curves_checked,
        "rational_points_checked": rational_points_checked,
        "gcd_divisibility_checks": gcd_checks,
        "height_bound_checks": height_bound_checks,
        "log_bound_checks": log_bound_checks,
        "no_sub_sqrt_ecdlp_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
