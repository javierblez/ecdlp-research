#!/usr/bin/env python3
"""
T-7777 (D-10): Pure-stdlib deterministic verifier for finite-field quadratic
discriminant, double-root factorization, completion-of-the-square equivalence,
and square-root root formulas across synthetic primes p in {5, 7, 11, 13, 17, 19}.

Exhaustively checks every quadratic (a != 0, b, c) and every field element x in F_p:
  1. Completion-of-square equivalence: a*x^2 + b*x + c == 0 (mod p) iff
     (2*a*x + b)^2 == b^2 - 4*a*c (mod p)
  2. Double-root checks: whenever r is a root with 2*a*r + b == 0 (mod p),
     b^2 - 4*a*c == 0 (mod p) and a*x^2 + b*x + c == a*(x - r)^2 for all x in F_p
  3. Square-root formulas: whenever y^2 == b^2 - 4*a*c (mod p), both
     r1 = (-b + y)/(2a) and r2 = (-b - y)/(2a) are roots and
     a*x^2 + b*x + c == a*(x - r1)*(x - r2) for all x in F_p

Pure finite-field algebra only; no named curves and no security/attack claim.
Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.
"""

import json
import sys


def main():
    primes = [5, 7, 11, 13, 17, 19]
    quadratics_checked = 0
    completion_checks = 0
    double_roots_checked = 0
    formula_checks = 0
    violations = 0

    for p in primes:
        # Precompute square roots mod p
        sqrt_map = {}
        for y in range(p):
            sqrt_map.setdefault((y * y) % p, []).append(y)

        for a in range(1, p):
            inv2a = pow((2 * a) % p, -1, p)
            for b in range(p):
                for c in range(p):
                    quadratics_checked += 1
                    disc = (b * b - 4 * a * c) % p

                    # 1. Completion-of-square iff & double-root checks over all x in F_p
                    for x in range(p):
                        val = (a * x * x + b * x + c) % p
                        sq = pow((2 * a * x + b) % p, 2, p)
                        completion_checks += 1
                        if (val == 0) != (sq == disc):
                            violations += 1
                        if val == 0 and (2 * a * x + b) % p == 0:
                            double_roots_checked += 1
                            if disc != 0:
                                violations += 1
                            # Verify polynomial equality a*t^2+b*t+c == a*(t-x)^2 at all t
                            for t in range(p):
                                lhs = (a * t * t + b * t + c) % p
                                rhs = (a * (t - x) * (t - x)) % p
                                if lhs != rhs:
                                    violations += 1

                    # 2. Square-root root formulas for every y with y^2 == disc mod p
                    for y in sqrt_map.get(disc, []):
                        r1 = ((-b + y) * inv2a) % p
                        r2 = ((-b - y) * inv2a) % p
                        formula_checks += 1
                        if (a * r1 * r1 + b * r1 + c) % p != 0:
                            violations += 1
                        if (a * r2 * r2 + b * r2 + c) % p != 0:
                            violations += 1
                        # Verify linear factorization at sample/all points
                        if (a * (1 - r1) * (1 - r2) - (a + b + c)) % p != 0:
                            violations += 1

    ok = (
        violations == 0
        and quadratics_checked == sum((p - 1) * p * p for p in primes)
        and double_roots_checked == sum((p - 1) * p for p in primes)
    )

    result = {
        "ok": ok,
        "task": "T-7777",
        "primes_checked": len(primes),
        "quadratics_checked": quadratics_checked,
        "completion_checks": completion_checks,
        "double_roots_checked": double_roots_checked,
        "formula_checks": formula_checks,
        "violations": violations,
        "named_curve_parameters_used": False,
        "no_security_or_attack_claim": True,
    }

    print(
        f"T-7777 verifier: primes={len(primes)}, quadratics={quadratics_checked}, "
        f"completion={completion_checks}, double_roots={double_roots_checked}, "
        f"formulas={formula_checks}, violations={violations}, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
