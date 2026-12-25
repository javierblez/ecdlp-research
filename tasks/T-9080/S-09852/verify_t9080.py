#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-9080:
Checks (x^2 + x*y + y^2) * (x^2 - x*y + y^2) = x^4 + x^2*y^2 + y^4
over all exact integer pairs (x, y) in [-20, 20]^2 and 1,000 seeded random
modular pairs each for primes p in {101, 1009, 10007}.

Emits flat timing-free scalar ECDLP_RESULT_JSON on final stdout line.
Pure algebraic ring identity verification; no named curves or security claim.
"""

import json
import random
import sys
import time

SEED = 9080
INT_LO = -20
INT_HI = 20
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

    # 1. Exhaustive integer grid [-20, 20]^2 (1,681 pairs)
    int_checked = 0
    int_passed = 0
    int_diff_sq_passed = 0
    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            int_checked += 1
            f1 = x * x + x * y + y * y
            f2 = x * x - x * y + y * y
            rhs = x ** 4 + (x * x) * (y * y) + y ** 4
            diff_sq = (x * x + y * y) ** 2 - (x * y) ** 2
            if f1 * f2 == rhs:
                int_passed += 1
            else:
                violations += 1
            if diff_sq == rhs:
                int_diff_sq_passed += 1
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
            f1 = (x * x + x * y + y * y) % p
            f2 = (x * x - x * y + y * y) % p
            rhs = (pow(x, 4, p) + (x * x % p) * (y * y % p) + pow(y, 4, p)) % p
            mod_checked_total += 1
            if (f1 * f2) % p == rhs:
                passed_p += 1
                mod_passed_total += 1
            else:
                violations += 1
        mod_passed_by_p[p] = passed_p

    elapsed = time.perf_counter() - t0
    print(
        f"[T-9080] verified {int_passed}/{int_checked} int pairs and "
        f"{mod_passed_total}/{mod_checked_total} mod pairs in {elapsed:.4f}s (violations={violations})",
        file=sys.stderr,
    )

    results = {
        "task": "T-9080",
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_pairs_checked": int_checked,
        "int_pairs_passed": int_passed,
        "int_diff_sq_passed": int_diff_sq_passed,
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
            and int_diff_sq_passed == int_checked
            and mod_passed_total == mod_checked_total
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
