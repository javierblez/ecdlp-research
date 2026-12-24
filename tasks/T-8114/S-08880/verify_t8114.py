#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8114 (quadratic formula identities).

Over small prime fields p > 2, for all monic/nonzero quadratics aX^2+bX+c with
a != 0, checks evaluation/derivative formulas, Vieta relations for pairs of
distinct roots, factorization identity, root iff square criterion, explicit
double root r=-b/(2a), and double-root iff discriminant zero.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json


def qeval(a, b, c, r, p):
    return (a * r * r + b * r + c) % p


def main():
    violations = 0
    primes = [5, 7, 11, 13, 17, 19, 23, 29]
    eval_checks = root_iff_checks = vieta_checks = factor_checks = 0
    double_iff_checks = explicit_double_checks = 0
    for p in primes:
        for a in range(1, p):
            for b in range(p):
                for c in range(p):
                    disc = (b * b - 4 * a * c) % p
                    roots = [r for r in range(p) if qeval(a, b, c, r, p) == 0]
                    for r in roots:
                        # root iff square criterion: (2ar+b)^2 = b^2-4ac
                        lhs = pow((2 * a * r + b) % p, 2, p)
                        if lhs == disc:
                            root_iff_checks += 1
                        else:
                            violations += 1
                    # For every r in F_p, eval=0 iff square identity
                    for r in range(p):
                        ev = qeval(a, b, c, r, p)
                        lhs = pow((2 * a * r + b) % p, 2, p)
                        if (ev == 0) != (lhs == disc):
                            violations += 1
                        else:
                            eval_checks += 1
                    # Vieta & factorization for distinct roots
                    if len(roots) >= 2:
                        r1, r2 = roots[0], roots[1]
                        inv_a = pow(a, -1, p)
                        if ((r1 + r2) % p == (-b * inv_a) % p
                                and (r1 * r2) % p == (c * inv_a) % p):
                            vieta_checks += 1
                        else:
                            violations += 1
                        # factorization coefficients: a X^2 - a(r1+r2) X + a r1 r2
                        if (a % p == a % p
                                and (-a * (r1 + r2)) % p == b % p
                                and (a * r1 * r2) % p == c % p):
                            factor_checks += 1
                        else:
                            violations += 1
                    # double root iff disc zero
                    has_common = any(
                        qeval(a, b, c, r, p) == 0
                        and ((2 * a * r + b) % p == 0)
                        for r in range(p)
                    )
                    if has_common == (disc == 0):
                        double_iff_checks += 1
                    else:
                        violations += 1
                    if disc == 0:
                        r = (-b * pow((2 * a) % p, -1, p)) % p
                        if qeval(a, b, c, r, p) == 0 and (2 * a * r + b) % p == 0:
                            explicit_double_checks += 1
                        else:
                            violations += 1
    out = {
        "task": "T-8114",
        "ok": violations == 0 and explicit_double_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "eval_root_square_checks": eval_checks,
        "root_iff_square_checks": root_iff_checks,
        "vieta_checks": vieta_checks,
        "factorization_checks": factor_checks,
        "double_root_iff_disc_zero_checks": double_iff_checks,
        "explicit_double_root_checks": explicit_double_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8114 quadratic formula verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
