#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8055:
Short Weierstrass cubic repeated-root criterion and discriminant 4a^3+27b^2.

Over small prime fields p > 3 (so 2,3 != 0), checks for all (a,b) in F_p^2:
  1. evaluation and derivative formulas for f(X)=X^3+aX+b;
  2. r common root of f and f' iff r^3+ar+b=0 and 3r^2+a=0;
  3. when a!=0 and 4a^3+27b^2=0, r=-3b/(2a) is a common root;
  4. exact iff: exists common root iff 4a^3+27b^2=0;
  5. disc nonzero iff no repeated/common root.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def main():
    violations = 0
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    eval_formula_checks = deriv_formula_checks = common_iff_checks = 0
    disc_iff_checks = explicit_root_checks = no_root_checks = 0
    for p in primes:
        # f(X)=X^3+aX+b coefficients [b,a,0,1]; derivative [a,0,3].
        for a in range(p):
            for b in range(p):
                f_coeffs = [b % p, a % p, 0, 1]
                df_coeffs = [a % p, 0, 3 % p]
                disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                has_common = False
                for r in range(p):
                    fv = poly_eval(f_coeffs, r, p)
                    dfv = poly_eval(df_coeffs, r, p)
                    f_form = (pow(r, 3, p) + a * r + b) % p
                    df_form = (3 * r * r + a) % p
                    if fv == f_form:
                        eval_formula_checks += 1
                    else:
                        violations += 1
                    if dfv == df_form:
                        deriv_formula_checks += 1
                    else:
                        violations += 1
                    common_poly = (fv == 0 and dfv == 0)
                    common_form = (f_form == 0 and df_form == 0)
                    if common_poly == common_form:
                        common_iff_checks += 1
                    else:
                        violations += 1
                    if common_poly:
                        has_common = True
                if has_common == (disc == 0):
                    disc_iff_checks += 1
                else:
                    violations += 1
                if (not has_common) == (disc != 0):
                    no_root_checks += 1
                else:
                    violations += 1
                if a != 0 and disc == 0:
                    r = (-3 * b * pow((2 * a) % p, -1, p)) % p
                    if (pow(r, 3, p) + a * r + b) % p == 0 and (3 * r * r + a) % p == 0:
                        explicit_root_checks += 1
                    else:
                        violations += 1
    out = {
        "task": "T-8055",
        "ok": violations == 0 and explicit_root_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "eval_formula_checks": eval_formula_checks,
        "derivative_formula_checks": deriv_formula_checks,
        "common_root_iff_checks": common_iff_checks,
        "disc_iff_exists_common_root_checks": disc_iff_checks,
        "explicit_root_checks": explicit_root_checks,
        "no_repeated_root_iff_disc_ne_zero_checks": no_root_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8055 short Weierstrass cubic discriminant verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
