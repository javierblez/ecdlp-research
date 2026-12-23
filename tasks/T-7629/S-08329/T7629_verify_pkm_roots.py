#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7629 prime-field PKM root and chain counts."""
import json
import math


def iter_pow(qs, x, p):
    y = x % p
    for q in qs:
        y = pow(y, q, p)
    return y


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return n == d
        d += 1
    return True


def main():
    primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 73, 101, 127, 257]
    violations = 0
    root_cases = 0
    chain_cases = 0
    x_checks = 0
    for p in primes:
        if not is_prime(p):
            violations += 1
        for S in [1, 2, 3, 4, 5, 6, 8, 12, 16, 24]:
            cnt = sum(1 for x in range(p) if pow(x, S, p) == 1)
            x_checks += p
            root_cases += 1
            if cnt != math.gcd(S, p - 1) or cnt > S:
                violations += 1
        for qs in [[2], [2, 2], [2, 2, 2], [3, 5], [2, 7], [2, 2, 3], [5, 4, 2]]:
            prod = 1
            for q in qs:
                prod *= q
            cnt = sum(1 for x in range(p) if iter_pow(qs, x, p) == 1)
            x_checks += p
            chain_cases += 1
            if cnt != math.gcd(prod, p - 1) or cnt > prod:
                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "root_count_cases": root_cases,
        "chain_cases": chain_cases,
        "x_checks": x_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
