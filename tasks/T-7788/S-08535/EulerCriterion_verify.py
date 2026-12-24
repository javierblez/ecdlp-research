#!/usr/bin/env python3
"""Pure-stdlib verifier for Euler criterion and half-power sign in prime fields."""
import json


def main():
    violations = 0
    cases = 0
    nonzero_cases = 0
    sign_checks = 0
    for p in [3, 5, 7, 11, 13, 17, 19]:
        squares = {(x * x) % p for x in range(p)}
        for a in range(p):
            cases += 1
            is_sq = a in squares
            pw = pow(a, (p - 1) // 2, p) if a != 0 else 0
            if (is_sq != (a == 0 or pw == 1)):
                violations += 1
            if a != 0:
                nonzero_cases += 1
                if pw not in (1, p - 1):
                    violations += 1
                sign_checks += 1
                if (pw == 1) != is_sq:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": 7,
        "cases": cases,
        "nonzero_cases": nonzero_cases,
        "sign_checks": sign_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
