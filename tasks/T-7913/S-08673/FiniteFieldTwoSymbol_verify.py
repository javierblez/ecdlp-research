#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for Legendre symbols of 2 and -2 mod odd primes."""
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else (1 if v == 1 else 0)


def main():
    primes = [p for p in range(3, 48) if is_prime(p)]
    violations = 0
    primes_checked = 0
    two_checks = 0
    neg_two_checks = 0
    one_cases = 0
    neg_one_cases = 0
    for p in primes:
        primes_checked += 1
        chi2 = legendre(2, p)
        chim2 = legendre(-2, p)
        two_checks += 2
        neg_two_checks += 2
        if (chi2 == 1) != (p % 8 == 1 or p % 8 == 7):
            violations += 1
        if (chi2 == -1) != (p % 8 == 3 or p % 8 == 5):
            violations += 1
        if (chim2 == 1) != (p % 8 == 1 or p % 8 == 3):
            violations += 1
        if (chim2 == -1) != (p % 8 == 5 or p % 8 == 7):
            violations += 1
        if chi2 == 1:
            one_cases += 1
        if chi2 == -1:
            neg_one_cases += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "legendre_two_checks": two_checks,
        "legendre_neg_two_checks": neg_two_checks,
        "two_equals_one_cases": one_cases,
        "two_equals_neg_one_cases": neg_one_cases,
        "named_curve_parameters_used": False,
    }
    print("Legendre symbol at 2 and -2 verifier: synthetic odd prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
