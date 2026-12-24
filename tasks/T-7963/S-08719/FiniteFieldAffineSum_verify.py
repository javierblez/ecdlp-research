#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for affine sum invariance in ZMod p."""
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
    translation_checks = 0
    scaling_checks = 0
    affine_checks = 0
    square_checks = 0
    for p in primes:
        primes_checked += 1
        f = lambda z: (z * z * z + 3 * z) % p
        base = sum(f(x) for x in range(p)) % p
        for b in range(p):
            translation_checks += 1
            if sum(f((x + b) % p) for x in range(p)) % p != base:
                violations += 1
        for c in range(1, p):
            scaling_checks += 1
            if sum(f((c * x) % p) for x in range(p)) % p != base:
                violations += 1
        for c in range(1, min(p, 5)):
            for b in range(p):
                affine_checks += 1
                if sum(f((c * x + b) % p) for x in range(p)) % p != base:
                    violations += 1
                square_checks += 1
                lhs = sum(pow((c * x + b) % p, 2, p) for x in range(p)) % p
                rhs = sum(pow(x, 2, p) for x in range(p)) % p
                if lhs != rhs:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "translation_checks": translation_checks,
        "scaling_checks": scaling_checks,
        "affine_checks": affine_checks,
        "shifted_square_checks": square_checks,
        "named_curve_parameters_used": False,
    }
    print("Affine sum-invariance verifier: synthetic prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
