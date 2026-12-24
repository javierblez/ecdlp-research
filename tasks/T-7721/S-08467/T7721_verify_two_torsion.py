#!/usr/bin/env python3
"""T-7721: Pure-stdlib exhaustive verifier for short Weierstrass two-torsion criterion
and explicit doubling formulas over all nonsingular curves for p in {5, 7, 11, 13, 17, 19}.

No named-curve parameters, no security/attack claim, deterministic timing-free JSON.
"""

import json


PRIMES = [5, 7, 11, 13, 17, 19]


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_double(P, p, a):
    if P is None:
        return None
    x, y = P
    if (2 * y) % p == 0:
        return None
    lam = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def verify_all():
    curves_checked = 0
    total_points = 0
    two_torsion_affine_points = 0
    non_two_torsion_points = 0
    negY_checks = 0
    two_torsion_criterion_checks = 0
    doubling_formula_checks = 0
    rational_formula_checks = 0
    violations = 0

    for p in PRIMES:
        for a in range(p):
            for b in range(p):
                if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                    continue
                curves_checked += 1
                # Include O (None) in two-torsion check
                total_points += 1
                two_torsion_criterion_checks += 1
                if ec_double(None, p, a) is not None:
                    violations += 1

                for x in range(p):
                    rhs = (pow(x, 3, p) + a * x + b) % p
                    for y in range(p):
                        if (y * y) % p != rhs:
                            continue
                        total_points += 1
                        P = (x, y)

                        # (1) negY check
                        negY_checks += 1
                        negP = ec_neg(P, p)
                        if negP[1] != (-y) % p:
                            violations += 1

                        # (2) Two-torsion criterion: 2*P = O iff y = 0 (and P = -P)
                        dbl = ec_double(P, p, a)
                        two_torsion_criterion_checks += 1
                        is_two_tor = (dbl is None)
                        if is_two_tor != (y == 0) or (P == negP) != (y == 0):
                            violations += 1

                        if y == 0:
                            two_torsion_affine_points += 1
                            if (pow(x, 3, p) + a * x + b) % p != 0:
                                violations += 1
                        else:
                            non_two_torsion_points += 1
                            # (3) & (4) Tangent slope, addX, addY, on-curve
                            lam = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
                            x2 = (lam * lam - 2 * x) % p
                            y2 = (lam * (x - x2) - y) % p
                            mathlib_addY = (-(lam * (x2 - x) + y)) % p
                            doubling_formula_checks += 1
                            if dbl != (x2, y2) or y2 != mathlib_addY:
                                violations += 1
                            if (y2 * y2) % p != (pow(x2, 3, p) + a * x2 + b) % p:
                                violations += 1

                            # Explicit rational doubling formula
                            num = (pow(x, 4, p) - 2 * a * x * x - 8 * b * x + a * a) % p
                            den = (4 * (pow(x, 3, p) + a * x + b)) % p
                            x2_rat = (num * pow(den, -1, p)) % p
                            rational_formula_checks += 1
                            if x2_rat != x2:
                                violations += 1

    result = {
        "ok": violations == 0 and curves_checked == 942 and two_torsion_affine_points > 0,
        "violations": violations,
        "primes_checked": len(PRIMES),
        "curves_checked": curves_checked,
        "total_points_checked": total_points,
        "two_torsion_affine_points": two_torsion_affine_points,
        "non_two_torsion_points": non_two_torsion_points,
        "negY_checks": negY_checks,
        "two_torsion_criterion_checks": two_torsion_criterion_checks,
        "doubling_formula_checks": doubling_formula_checks,
        "rational_formula_checks": rational_formula_checks,
        "named_curve_parameters_used": False,
        "security_or_attack_claim": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    verify_all()
