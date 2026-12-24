#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for powers of -1 in odd prime fields ZMod p."""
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
    even_checks = 0
    odd_checks = 0
    sq_checks = 0
    for p in primes:
        primes_checked += 1
        m1 = (-1) % p
        if (m1 * m1) % p != 1:
            violations += 1
        sq_checks += 1
        for k in range(0, 21):
            val = pow(m1, k, p)
            if k % 2 == 0:
                even_checks += 1
                if val != 1:
                    violations += 1
            else:
                odd_checks += 1
                if val != p - 1:
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": primes_checked,
        "neg_one_sq_checks": sq_checks,
        "even_power_checks": even_checks,
        "odd_power_checks": odd_checks,
        "named_curve_parameters_used": False,
    }
    print("Neg-one power verifier: synthetic odd prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
