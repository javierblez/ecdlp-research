#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for quadratic discriminant root laws over F_p."""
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
    primes = [p for p in range(3, 24) if is_prime(p)]
    violations = 0
    primes_checked = 0
    identity_checks = 0
    iff_checks = 0
    sqrt_formula_checks = 0
    nonsquare_rejection_checks = 0
    for p in primes:
        primes_checked += 1
        squares = {(x * x) % p: x for x in range(p)}
        for a in range(1, p):
            for b in range(p):
                for c in range(p):
                    disc = (b * b - 4 * a * c) % p
                    # identity on sample x=0,1
                    for x in (0, 1):
                        identity_checks += 1
                        p1 = (2 * a * x + b) ** 2 - (b * b - 4 * a * c)
                        p2 = 4 * a * (a * x * x + b * x + c)
                        if p1 != p2:
                            violations += 1
                    roots = [x for x in range(p) if (a * x * x + b * x + c) % p == 0]
                    iff_checks += 1
                    if (len(roots) > 0) != (disc in squares):
                        violations += 1
                    if disc in squares:
                        s = squares[disc]
                        inv2a = pow((2 * a) % p, -1, p)
                        xstar = ((-b + s) * inv2a) % p
                        sqrt_formula_checks += 1
                        if (a * xstar * xstar + b * xstar + c) % p != 0:
                            violations += 1
                    else:
                        nonsquare_rejection_checks += 1
                        if roots:
                            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "discriminant_identity_checks": identity_checks,
        "root_iff_square_checks": iff_checks,
        "sqrt_formula_checks": sqrt_formula_checks,
        "nonsquare_rejection_checks": nonsquare_rejection_checks,
        "named_curve_parameters_used": False,
    }
    print("Quadratic discriminant-root verifier: synthetic prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
