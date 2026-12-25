#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for the sum-of-sixth-powers factorization.

Checks the commutative-ring identity

    a^6 + b^6 = (a^2 + b^2) * (a^4 - a^2*b^2 + b^4)

1. exactly over integers a, b in [-10, 10];
2. modulo the primes 101, 1009, 10007 for 1000 deterministic random pairs each
   (all arithmetic mod p, mirroring the CommRing statement over F_p).

No named curves, no ECDLP complexity or security claim. Timing-free,
flat scalar ECDLP_RESULT_JSON output only.
"""

import json
import random

PRIMES = [101, 1009, 10007]
PAIRS_PER_PRIME = 1000
SEED = 9030


def check_identity(a, b, modulus=None):
    """Return True iff a^6 + b^6 == (a^2+b^2)*(a^4 - a^2*b^2 + b^4) in the ring."""
    if modulus is None:
        lhs = a ** 6 + b ** 6
        rhs = (a ** 2 + b ** 2) * (a ** 4 - a ** 2 * b ** 2 + b ** 4)
        return lhs == rhs
    lhs = (pow(a, 6, modulus) + pow(b, 6, modulus)) % modulus
    rhs = ((a * a % modulus + b * b % modulus) % modulus) * (
        (pow(a, 4, modulus) - pow(a, 2, modulus) * pow(b, 2, modulus) + pow(b, 4, modulus)) % modulus
    ) % modulus
    return lhs % modulus == rhs % modulus


def main():
    integer_pairs = 0
    integer_violations = 0
    for a in range(-10, 11):
        for b in range(-10, 11):
            integer_pairs += 1
            if not check_identity(a, b):
                integer_violations += 1

    rng = random.Random(SEED)
    mod_violations = 0
    mod_checks = 0
    per_prime = {}
    for p in PRIMES:
        viol = 0
        for _ in range(PAIRS_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            mod_checks += 1
            if not check_identity(a, b, modulus=p):
                viol += 1
        mod_violations += viol
        per_prime[str(p)] = PAIRS_PER_PRIME - viol

    ok = integer_violations == 0 and mod_violations == 0
    result = {
        "ok": ok,
        "integer_pairs_checked": integer_pairs,
        "integer_violations": integer_violations,
        "mod_checks_total": mod_checks,
        "mod_violations": mod_violations,
        "prime_101_pass": per_prime["101"],
        "prime_1009_pass": per_prime["1009"],
        "prime_10007_pass": per_prime["10007"],
        "seed": SEED,
    }
    print("ECDLP_RESULT_JSON " + json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
