#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-9081:
Checks x^3 + y^3 = (x + y)^3 - 3*x*y*(x + y) over all exact integer pairs
(x, y) in [-30, 30]^2 and 1,000 seeded random modular pairs each for primes
p in {101, 1009, 10007}.

Emits flat timing-free scalar ECDLP_RESULT_JSON on final stdout line.
Pure algebraic ring identity verification; no named curves or security claim.
"""

import json
import random
import sys
import time

SEED = 9081
INT_LO = -30
INT_HI = 30
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exhaustive integer grid [-30, 30]^2 (3,721 pairs)
    int_checked = 0
    int_passed = 0
    int_diff_passed = 0
    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            int_checked += 1
            lhs = x ** 3 + y ** 3
            s = x + y
            rhs = s ** 3 - 3 * x * y * s
            if lhs == rhs:
                int_passed += 1
            else:
                violations += 1
            d = x - y
            if x ** 3 - y ** 3 == d ** 3 + 3 * x * y * d:
                int_diff_passed += 1
            else:
                violations += 1

    # 2. Seeded modular verification over primes 101, 1009, 10007 (1,000 pairs each)
    rng = random.Random(SEED)
    mod_passed_by_p = {}
    mod_checked_total = 0
    mod_passed_total = 0
    all_primes_ok = True
    for p in MOD_PRIMES:
        if not is_prime(p):
            all_primes_ok = False
            violations += 1
        passed_p = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            lhs = (pow(x, 3, p) + pow(y, 3, p)) % p
            s = (x + y) % p
            rhs = (pow(s, 3, p) - 3 * x * y * s) % p
            mod_checked_total += 1
            if lhs == rhs:
                passed_p += 1
                mod_passed_total += 1
            else:
                violations += 1
        mod_passed_by_p[p] = passed_p

    elapsed = time.perf_counter() - t0
    print(
        f"[T-9081] verified {int_passed}/{int_checked} int pairs and "
        f"{mod_passed_total}/{mod_checked_total} mod pairs in {elapsed:.4f}s (violations={violations})",
        file=sys.stderr,
    )

    results = {
        "task": "T-9081",
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_pairs_checked": int_checked,
        "int_pairs_passed": int_passed,
        "int_diff_passed": int_diff_passed,
        "mod_primes_certified": all_primes_ok,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_passed_by_p[101],
        "mod_1009_passed": mod_passed_by_p[1009],
        "mod_10007_passed": mod_passed_by_p[10007],
        "mod_pairs_checked": mod_checked_total,
        "mod_pairs_passed": mod_passed_total,
        "violations": violations,
        "computation_ok": (
            violations == 0
            and all_primes_ok
            and int_passed == int_checked
            and int_diff_passed == int_checked
            and mod_passed_total == mod_checked_total
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
