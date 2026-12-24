#!/usr/bin/env python3
"""T-7722: Pure-stdlib exhaustive verifier for short Weierstrass tangent-line
cubic factorization and third intersection point over all nonsingular curves
for p in {5, 7, 11, 13, 17, 19}.

No named-curve parameters, no security/attack claim, deterministic timing-free JSON.
"""

import json


PRIMES = [5, 7, 11, 13, 17, 19]


def poly_mul(p1, p2, mod):
    out = [0] * (len(p1) + len(p2) - 1)
    for i, c1 in enumerate(p1):
        for j, c2 in enumerate(p2):
            out[i + j] = (out[i + j] + c1 * c2) % mod
    return out


def poly_eval(poly, x, mod):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % mod
    return acc


def poly_deriv(poly, mod):
    return [(i * poly[i]) % mod for i in range(1, len(poly))]


def verify_all():
    curves_checked = 0
    tangent_points_checked = 0
    factorization_checks = 0
    double_root_deriv_checks = 0
    third_point_on_curve_checks = 0
    mathlib_add_coord_matches = 0
    flex_triple_root_points = 0
    violations = 0

    for p in PRIMES:
        for a in range(p):
            for b in range(p):
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                curves_checked += 1
                for x in range(p):
                    rhs = (pow(x, 3, p) + a * x + b) % p
                    for y in range(1, p):
                        if (y * y) % p != rhs:
                            continue
                        tangent_points_checked += 1

                        # Doubling slope and intercept
                        m = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
                        t = (y - m * x) % p
                        if (m * x + t) % p != y or (m * (2 * y)) % p != (3 * x * x + a) % p:
                            violations += 1

                        # Tangent residual cubic X^3 + a*X + b - (m*X + t)^2
                        x3 = (m * m - 2 * x) % p
                        lhs_poly = [
                            (b - t * t) % p,
                            (a - 2 * m * t) % p,
                            (-m * m) % p,
                            1,
                        ]
                        lin_x = [(-x) % p, 1]
                        lin_x3 = [(-x3) % p, 1]
                        rhs_poly = poly_mul(poly_mul(lin_x, lin_x, p), lin_x3, p)
                        factorization_checks += 1
                        if lhs_poly != rhs_poly:
                            violations += 1

                        # Double-root vanishing (eval and formal derivative at x)
                        double_root_deriv_checks += 1
                        if poly_eval(lhs_poly, x, p) != 0:
                            violations += 1
                        if poly_eval(poly_deriv(lhs_poly, p), x, p) != 0:
                            violations += 1

                        # Third intersection point (x3, m*x3 + t) and reflection
                        y3_line = (m * x3 + t) % p
                        y3_neg = (-y3_line) % p
                        third_point_on_curve_checks += 1
                        if (y3_line * y3_line) % p != (pow(x3, 3, p) + a * x3 + b) % p:
                            violations += 1
                        if (y3_neg * y3_neg) % p != (pow(x3, 3, p) + a * x3 + b) % p:
                            violations += 1

                        # Mathlib Affine.addX / addY match
                        mathlib_addX = (m * m - 2 * x) % p
                        mathlib_addY = (-(m * (mathlib_addX - x) + y)) % p
                        mathlib_add_coord_matches += 1
                        if mathlib_addX != x3 or mathlib_addY != y3_neg:
                            violations += 1

                        # Flex (triple root) check: m^2 == 3*x iff lhs_poly == (X - x)^3
                        if (m * m) % p == (3 * x) % p:
                            flex_triple_root_points += 1
                            cube = poly_mul(poly_mul(lin_x, lin_x, p), lin_x, p)
                            if lhs_poly != cube:
                                violations += 1

    result = {
        "ok": violations == 0 and curves_checked == 942 and tangent_points_checked == 13878,
        "violations": violations,
        "primes_checked": len(PRIMES),
        "curves_checked": curves_checked,
        "tangent_points_checked": tangent_points_checked,
        "factorization_checks": factorization_checks,
        "double_root_deriv_checks": double_root_deriv_checks,
        "third_point_on_curve_checks": third_point_on_curve_checks,
        "mathlib_add_coord_matches": mathlib_add_coord_matches,
        "flex_triple_root_points": flex_triple_root_points,
        "named_curve_parameters_used": False,
        "security_or_attack_claim": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    verify_all()
