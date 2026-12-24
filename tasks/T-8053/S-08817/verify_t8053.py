#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8053 (polynomial value sums in ZMod p)."""
import json


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def main():
    violations = 0
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    pow_sum_checks = vanish_checks = top_coeff_checks = zero_coeff_checks = constant_checks = 0
    for p in primes:
        s = sum(pow(x, p - 1, p) for x in range(p)) % p
        if s == (p - 1) % p:
            pow_sum_checks += 1
        else:
            violations += 1
        # Deterministic polynomials of various families
        polys = []
        # constant polys
        for c in [0, 1, 2, p - 1]:
            polys.append(([c], True))
        # degree <= p-1 with various top coefficients, and degree < p-1
        for top in [0, 1, 2, p - 1]:
            coeffs = [(i * i + 3 * i + 1) % p for i in range(p - 1)] + [top]
            polys.append((coeffs, False))
        for deg in range(0, max(1, p - 1)):
            coeffs = [((7 * i + 5) % p) for i in range(deg + 1)]
            polys.append((coeffs, False))
        for coeffs, is_const in polys:
            val = sum(poly_eval(coeffs, x, p) for x in range(p)) % p
            deg = len(coeffs) - 1
            if is_const:
                if val == 0:
                    constant_checks += 1
                else:
                    violations += 1
            if deg < p - 1:
                if val == 0:
                    vanish_checks += 1
                else:
                    violations += 1
            if deg <= p - 1:
                top = coeffs[p - 1] if len(coeffs) > p - 1 else 0
                if val == (-top) % p:
                    top_coeff_checks += 1
                else:
                    violations += 1
                if top == 0:
                    if val == 0:
                        zero_coeff_checks += 1
                    else:
                        violations += 1
    out = {
        "task": "T-8053",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "pow_card_sub_one_checks": pow_sum_checks,
        "vanish_below_degree_checks": vanish_checks,
        "top_coefficient_checks": top_coeff_checks,
        "zero_top_coefficient_checks": zero_coeff_checks,
        "constant_polynomial_checks": constant_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8053 polynomial value sum verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
