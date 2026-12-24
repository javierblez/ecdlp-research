#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7686:
Semaev S3 factorization, P+Q / P-Q / doubling vanishing, and exact iff zero criterion
on small synthetic nonsingular short Weierstrass curves over p in {7, 11, 13, 17, 19}.

No named-curve parameters and no security/attack claim.
"""

import json


def s3_eval(a, b, u, v, w, p):
    return (
        ((u - v) * (u - v) * w * w)
        - 2 * ((u + v) * (u * v + a) + 2 * b) * w
        + ((u * v - a) * (u * v - a) - 4 * b * (u + v))
    ) % p


def x_plus(u, y1, v, y2, p):
    lam = ((y2 - y1) * pow((v - u) % p, -1, p)) % p
    return (lam * lam - u - v) % p


def x_minus(u, y1, v, y2, p):
    lam = ((-y2 - y1) * pow((v - u) % p, -1, p)) % p
    return (lam * lam - u - v) % p


def x_double(a, x, y, p):
    lam = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    return (lam * lam - 2 * x) % p


def curve_points(a, b, p):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def main():
    # Two synthetic nonsingular curves per prime for p in {7, 11, 13, 17, 19} (10 curves total)
    curves = [
        (7, 1, 1),
        (7, 2, 3),
        (11, 1, 6),
        (11, 2, 4),
        (13, 1, 0),
        (13, 2, 1),
        (17, 2, 2),
        (17, 1, 0),
        (19, 0, 1),
        (19, 1, 2),
    ]

    violations = 0
    distinct_factor_checks = 0
    distinct_iff_checks = 0
    doubling_factor_checks = 0
    doubling_iff_checks = 0
    symmetry_checks = 0

    for p, a, b in curves:
        if (4 * a * a * a + 27 * b * b) % p == 0:
            violations += 1
            continue
        pts = curve_points(a, b, p)
        # Canonical representative per x-coordinate (plus check both signs for doubling)
        by_x = {}
        for P in pts:
            if P[0] not in by_x:
                by_x[P[0]] = P
        reps = [by_x[x] for x in sorted(by_x.keys())]

        # Distinct-x factorization, P+Q / P-Q vanishing, and exhaustive w in F_p iff check
        for i in range(len(reps)):
            u, y1 = reps[i]
            for j in range(i + 1, len(reps)):
                v, y2 = reps[j]
                xp = x_plus(u, y1, v, y2, p)
                xm = x_minus(u, y1, v, y2, p)
                if s3_eval(a, b, u, v, xp, p) != 0:
                    violations += 1
                if s3_eval(a, b, u, v, xm, p) != 0:
                    violations += 1
                for w in range(p):
                    val = s3_eval(a, b, u, v, w, p)
                    fac = (((u - v) * (u - v)) * (w - xp) * (w - xm)) % p
                    distinct_factor_checks += 1
                    if val != fac:
                        violations += 1
                    distinct_iff_checks += 1
                    if (val == 0) != (w == xp or w == xm):
                        violations += 1
                    symmetry_checks += 1
                    if val != s3_eval(a, b, v, u, w, p) or val != s3_eval(a, b, u, w, v, p):
                        violations += 1

        # Tangent/doubling factorization, vanishing, and exhaustive w in F_p iff check
        for x, y in pts:
            if y == 0:
                continue
            xd = x_double(a, x, y, p)
            if s3_eval(a, b, x, x, xd, p) != 0:
                violations += 1
            for w in range(p):
                val = s3_eval(a, b, x, x, w, p)
                fac = (-4 * y * y * (w - xd)) % p
                doubling_factor_checks += 1
                if val != fac:
                    violations += 1
                doubling_iff_checks += 1
                if (val == 0) != (w == xd):
                    violations += 1

    result = {
        "ok": violations == 0,
        "violations": violations,
        "primes_tested": 5,
        "curves_tested": len(curves),
        "distinct_factor_checks": distinct_factor_checks,
        "distinct_iff_checks": distinct_iff_checks,
        "doubling_factor_checks": doubling_factor_checks,
        "doubling_iff_checks": doubling_iff_checks,
        "symmetry_checks": symmetry_checks,
        "named_curve_parameters_used": False,
        "no_security_or_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
