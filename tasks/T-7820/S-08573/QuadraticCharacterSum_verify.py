#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for quadratic-character values/sums in ZMod p."""
import json


def main():
    primes = [3, 5, 7, 11, 13, 17, 19]
    violations = 0
    element_checks = 0
    dichotomy_checks = 0
    square_checks = 0
    root_count_checks = 0
    sum_checks = 0
    for p in primes:
        squares = {(x * x) % p for x in range(p)}
        total = 0
        for a in range(p):
            element_checks += 1
            if a == 0:
                chi = 0
            elif a in squares:
                chi = 1
            else:
                chi = -1
            total += chi
            if a != 0:
                dichotomy_checks += 1
                if chi not in (1, -1):
                    violations += 1
                square_checks += 1
                if (chi == 1) != (a in squares):
                    violations += 1
            roots = sum(1 for x in range(p) if (x * x) % p == a)
            root_count_checks += 1
            if roots != chi + 1:
                violations += 1
        sum_checks += 1
        if total != 0:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "element_checks": element_checks,
        "dichotomy_checks": dichotomy_checks,
        "square_iff_checks": square_checks,
        "sqrt_count_checks": root_count_checks,
        "zero_sum_checks": sum_checks,
        "named_curve_parameters_used": False,
    }
    print("Quadratic-character verifier: synthetic prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
