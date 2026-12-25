#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9029:
Signed cube sum identity (x + y)^3 + (x - y)^3 = 2*x*(x^2 + 3*y^2).

Checks:
  1. All 51 * 51 = 2,601 exact integer pairs (x, y) in [-25, 25]^2
     (plus companion difference, sign symmetries, and divisibility).
  2. 1,000 seeded random pairs each modulo primes 101, 1009, 10007 (3,000 total).

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout; raw wall-clock on stderr.
Pure algebraic ring-identity verification only; no named curves or security claim.
"""

import json
import random
import sys
import time

SEED = 9029
INT_MIN = -25
INT_MAX = 25
PRIMES = (101, 1009, 10007)
MOD_SAMPLES = 1000


def is_prime(n):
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

    primes_verified = sum(1 for p in PRIMES if is_prime(p))
    if primes_verified != len(PRIMES):
        violations += 1

    # 1. Exact integer grid [-25, 25]^2
    int_total = 0
    int_sum_pass = 0
    int_diff_pass = 0
    int_sym_pass = 0
    int_dvd_pass = 0
    for x in range(INT_MIN, INT_MAX + 1):
        for y in range(INT_MIN, INT_MAX + 1):
            int_total += 1
            lhs = (x + y) ** 3 + (x - y) ** 3
            rhs = 2 * x * (x * x + 3 * y * y)
            if lhs == rhs:
                int_sum_pass += 1
            else:
                violations += 1

            lhs_d = (x + y) ** 3 - (x - y) ** 3
            rhs_d = 2 * y * (3 * x * x + y * y)
            if lhs_d == rhs_d:
                int_diff_pass += 1
            else:
                violations += 1

            lhs_ny = (x - y) ** 3 + (x + y) ** 3
            lhs_nx = (-x + y) ** 3 + (-x - y) ** 3
            if lhs_ny == rhs and lhs_nx == -rhs:
                int_sym_pass += 1
            else:
                violations += 1

            ok_2x = (lhs == 0) if x == 0 else (lhs % (2 * x) == 0)
            q = x * x + 3 * y * y
            ok_q = (lhs == 0) if q == 0 else (lhs % q == 0)
            if ok_2x and ok_q:
                int_dvd_pass += 1
            else:
                violations += 1

    # 2. Seeded modular pairs mod 101, 1009, 10007
    mod_pass = {}
    mod_total = 0
    mod_pass_total = 0
    for p in PRIMES:
        rng = random.Random(SEED * 100000 + p)
        passed = 0
        for _ in range(MOD_SAMPLES):
            x = rng.randrange(0, p)
            y = rng.randrange(0, p)
            lhs = (pow(x + y, 3, p) + pow(x - y, 3, p)) % p
            rhs = (2 * x * (x * x + 3 * y * y)) % p
            lhs_d = (pow(x + y, 3, p) - pow(x - y, 3, p)) % p
            rhs_d = (2 * y * (3 * x * x + y * y)) % p
            mod_total += 1
            if lhs == rhs and lhs_d == rhs_d:
                passed += 1
                mod_pass_total += 1
            else:
                violations += 1
        mod_pass[p] = passed

    res = {
        "task": "T-9029",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_pairs_total": int_total,
        "int_sum_pass": int_sum_pass,
        "int_diff_pass": int_diff_pass,
        "int_sym_pass": int_sym_pass,
        "int_dvd_pass": int_dvd_pass,
        "primes_verified": primes_verified,
        "mod_samples_per_prime": MOD_SAMPLES,
        "mod_101_pass": mod_pass[101],
        "mod_1009_pass": mod_pass[1009],
        "mod_10007_pass": mod_pass[10007],
        "mod_pairs_total": mod_total,
        "mod_pairs_pass": mod_pass_total,
        "total_checks": int_total + mod_total,
        "total_passed": int_sum_pass + mod_pass_total,
        "ok": violations == 0,
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[timing] verify_t9029.py elapsed={elapsed:.4f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
