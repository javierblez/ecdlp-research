#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for finite-field power sums in ZMod p."""
import json


def main():
    primes = [3, 5, 7, 11, 13, 17, 19]
    violations = 0
    exponents = 0
    unit_checks = 0
    all_checks = 0
    zero_checks = 0
    div_checks = 0
    nondiv_checks = 0
    below_checks = 0
    for p in primes:
        units = range(1, p)
        for k in range(1, 2 * (p - 1) + 2):
            exponents += 1
            unit_sum = sum(pow(u, k, p) for u in units) % p
            expected_unit = (p - 1) if k % (p - 1) == 0 else 0
            unit_checks += 1
            if unit_sum != expected_unit:
                violations += 1
            all_sum = sum(pow(x, k, p) for x in range(p)) % p
            all_checks += 1
            if k % (p - 1) == 0:
                div_checks += 1
                if all_sum != p - 1:
                    violations += 1
            else:
                nondiv_checks += 1
                if all_sum != 0:
                    violations += 1
            if k < p - 1:
                below_checks += 1
                if all_sum != 0:
                    violations += 1
        # Zeroth-power sum over all of ZMod p is p = 0.
        zero_checks += 1
        if sum(pow(x, 0, p) for x in range(p)) % p != 0:
            violations += 1
        # k=0 unit sum is p-1 = -1 mod p.
        unit_checks += 1
        if sum(pow(u, 0, p) for u in units) % p != p - 1:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "positive_exponents_checked": exponents,
        "unit_power_sum_checks": unit_checks,
        "all_element_power_sum_checks": all_checks,
        "zero_power_sum_checks": zero_checks,
        "divisible_exponent_checks": div_checks,
        "nondivisible_exponent_checks": nondiv_checks,
        "below_card_minus_one_checks": below_checks,
        "named_curve_parameters_used": False,
    }
    print("Finite-field power-sum verifier: synthetic prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
