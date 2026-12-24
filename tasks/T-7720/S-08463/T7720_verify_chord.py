#!/usr/bin/env python3
"""T-7720: Pure-stdlib verifier for short Weierstrass chord-line cubic factorization
and affine addition coordinate identification on synthetic nonsingular curves
over p in {7, 11, 13, 17, 19}.

No named-curve parameters, no security/attack claim, deterministic timing-free JSON.
"""

import json


PRIMES = [7, 11, 13, 17, 19]


def poly_mul(p1, p2, mod):
    out = [0] * (len(p1) + len(p2) - 1)
    for i, c1 in enumerate(p1):
        for j, c2 in enumerate(p2):
            out[i + j] = (out[i + j] + c1 * c2) % mod
    return out


def poly_sub(p1, p2, mod):
    n = max(len(p1), len(p2))
    out = []
    for i in range(n):
        c1 = p1[i] if i < len(p1) else 0
        c2 = p2[i] if i < len(p2) else 0
        out.append((c1 - c2) % mod)
    return out


def verify_all():
    curves_checked = 0
    distinct_pairs_checked = 0
    chord_poly_checks = 0
    third_point_on_curve_checks = 0
    add_coord_matches = 0
    doubling_tangent_checks = 0
    violations = 0

    # Deterministic synthetic nonsingular curves per prime: pick 4 nonsingular (a, b) per p
    for p in PRIMES:
        selected = []
        for a in range(p):
            for b in range(p):
                if (4 * pow(a, 3, p) + 27 * b * b) % p != 0:
                    if (a + 3 * b) % max(1, (p // 2)) == 1:
                        selected.append((a, b))
                        if len(selected) >= 4:
                            break
            if len(selected) >= 4:
                break

        for a, b in selected:
            curves_checked += 1
            pts = []
            for x in range(p):
                rhs = (pow(x, 3, p) + a * x + b) % p
                for y in range(p):
                    if (y * y) % p == rhs:
                        pts.append((x, y))

            # (1)-(4) Check all distinct-x pairs (u, y1), (v, y2)
            for u, y1 in pts:
                for v, y2 in pts:
                    if u == v:
                        continue
                    distinct_pairs_checked += 1
                    # Secant slope and intercept
                    m = ((y2 - y1) * pow((v - u) % p, -1, p)) % p
                    t = (y1 - m * u) % p
                    if (m * u + t) % p != y1 or (m * v + t) % p != y2:
                        violations += 1

                    # Polynomial identity:
                    # X^3 + a*X + b - (m*X + t)^2 == (X - u)*(X - v)*(X - (m^2 - u - v))
                    x3 = (m * m - u - v) % p
                    lhs_poly = [
                        (b - t * t) % p,
                        (a - 2 * m * t) % p,
                        (-m * m) % p,
                        1,
                    ]
                    rhs_poly = poly_mul(
                        poly_mul([(-u) % p, 1], [(-v) % p, 1], p),
                        [(-x3) % p, 1],
                        p,
                    )
                    chord_poly_checks += 1
                    if lhs_poly != rhs_poly:
                        violations += 1

                    # Third intersection point (x3, y3_line) and reflection (x3, -y3_line)
                    y3_line = (m * x3 + t) % p
                    y3_neg = (-y3_line) % p
                    third_point_on_curve_checks += 1
                    if (y3_line * y3_line) % p != (pow(x3, 3, p) + a * x3 + b) % p:
                        violations += 1
                    if (y3_neg * y3_neg) % p != (pow(x3, 3, p) + a * x3 + b) % p:
                        violations += 1

                    # Mathlib affine slope / addX / addY formulas
                    mathlib_slope = ((y1 - y2) * pow((u - v) % p, -1, p)) % p
                    mathlib_addX = (mathlib_slope * mathlib_slope - u - v) % p
                    mathlib_addY = (-(mathlib_slope * (mathlib_addX - u) + y1)) % p
                    add_coord_matches += 1
                    if mathlib_slope != m or mathlib_addX != x3 or mathlib_addY != y3_neg:
                        violations += 1

            # (5) Bonus: check tangent/doubling factorization for all y1 != 0
            for u, y1 in pts:
                if y1 == 0:
                    continue
                doubling_tangent_checks += 1
                m = ((3 * u * u + a) * pow((2 * y1) % p, -1, p)) % p
                t = (y1 - m * u) % p
                x3 = (m * m - 2 * u) % p
                y3_line = (m * x3 + t) % p
                lhs_poly = [
                    (b - t * t) % p,
                    (a - 2 * m * t) % p,
                    (-m * m) % p,
                    1,
                ]
                rhs_poly = poly_mul(
                    poly_mul([(-u) % p, 1], [(-u) % p, 1], p),
                    [(-x3) % p, 1],
                    p,
                )
                if lhs_poly != rhs_poly:
                    violations += 1
                if (y3_line * y3_line) % p != (pow(x3, 3, p) + a * x3 + b) % p:
                    violations += 1
                mathlib_addY = (-(m * (x3 - u) + y1)) % p
                if mathlib_addY != (-y3_line) % p:
                    violations += 1

    result = {
        "ok": violations == 0 and curves_checked == 20 and distinct_pairs_checked > 0,
        "violations": violations,
        "primes_checked": len(PRIMES),
        "curves_checked": curves_checked,
        "distinct_pairs_checked": distinct_pairs_checked,
        "chord_poly_checks": chord_poly_checks,
        "third_point_on_curve_checks": third_point_on_curve_checks,
        "add_coord_matches": add_coord_matches,
        "doubling_tangent_checks": doubling_tangent_checks,
        "named_curve_parameters_used": False,
        "security_or_attack_claim": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    verify_all()
