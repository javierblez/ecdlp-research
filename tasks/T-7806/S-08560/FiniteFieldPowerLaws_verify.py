#!/usr/bin/env python3
"""Pure-stdlib verifier for Fermat/inverse-power/periodicity laws in ZMod p."""
import json


def main():
    primes = [3, 5, 7, 11, 13, 17, 19]
    violations = 0
    elements = 0
    unit_checks = 0
    inverse_checks = 0
    product_checks = 0
    periodic_checks = 0
    for p in primes:
        for a in range(p):
            elements += 1
            if pow(a, p, p) != a:
                violations += 1
            if a == 0:
                continue
            unit_checks += 1
            if pow(a, p - 1, p) != 1:
                violations += 1
            inv = pow(a, p - 2, p)
            inverse_checks += 1
            if (a * inv) % p != 1:
                violations += 1
            product_checks += 1
            if prod_mod(a, inv, p) != 1:
                violations += 1
            for k in range(3):
                for m in range(3):
                    periodic_checks += 1
                    lhs = pow(a, k + m * (p - 1), p)
                    rhs = pow(a, k, p)
                    if lhs != rhs:
                        violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "elements_checked": elements,
        "fermat_checks": elements,
        "unit_fermat_checks": unit_checks,
        "inverse_power_checks": inverse_checks,
        "product_power_checks": product_checks,
        "periodic_power_checks": periodic_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


def prod_mod(a, b, p):
    return (a * b) % p


if __name__ == "__main__":
    main()
