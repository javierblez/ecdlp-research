#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for zero unit/inverse sums in ZMod p."""
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    primes = [p for p in range(3, 48) if is_prime(p)]
    violations = 0
    primes_checked = 0
    unit_sum_checks = 0
    inverse_sum_checks = 0
    all_sum_checks = 0
    equality_checks = 0
    for p in primes:
        primes_checked += 1
        units = list(range(1, p))
        su = sum(units) % p
        unit_sum_checks += 1
        if su != 0:
            violations += 1
        invs = [pow(u, p - 2, p) for u in units]
        si = sum(invs) % p
        inverse_sum_checks += 1
        if si != 0:
            violations += 1
        sa = sum(range(p)) % p
        all_sum_checks += 1
        if sa != 0:
            violations += 1
        equality_checks += 1
        if sa != si:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "unit_sum_checks": unit_sum_checks,
        "inverse_unit_sum_checks": inverse_sum_checks,
        "all_element_sum_checks": all_sum_checks,
        "nonzero_inverse_sum_equality_checks": equality_checks,
        "named_curve_parameters_used": False,
    }
    print("Unit/inverse sum verifier: synthetic odd prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
