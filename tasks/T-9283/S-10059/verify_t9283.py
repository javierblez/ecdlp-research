#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9283:
polynomial factorization
x^8 + x^6 + x^4 + x^2 + 1 = (x^4 + x^3 + x^2 + x + 1)*(x^4 - x^3 + x^2 - x + 1)
over exact integers x in [-20, 20] and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9283
INT_MIN = -20
INT_MAX = 20
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def lhs_int(x: int) -> int:
    x2 = x * x
    x4 = x2 * x2
    return x4 * x4 + x4 * x2 + x4 + x2 + 1


def rhs_int(x: int) -> int:
    x2 = x * x
    x3 = x2 * x
    x4 = x2 * x2
    f1 = x4 + x3 + x2 + x + 1
    f2 = x4 - x3 + x2 - x + 1
    return f1 * f2


def diff_sq_int(x: int) -> int:
    x2 = x * x
    x3 = x2 * x
    x4 = x2 * x2
    a = x4 + x2 + 1
    b = x3 + x
    return a * a - b * b


def lhs_mod(x: int, p: int) -> int:
    x2 = (x * x) % p
    x4 = (x2 * x2) % p
    return (x4 * x4 + x4 * x2 + x4 + x2 + 1) % p


def rhs_mod(x: int, p: int) -> int:
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    x4 = (x2 * x2) % p
    f1 = (x4 + x3 + x2 + x + 1) % p
    f2 = (x4 - x3 + x2 - x + 1) % p
    return (f1 * f2) % p


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_passed = 0
    int_diff_sq_passed = 0
    int_tenth_passed = 0
    int_even_passed = 0
    int_max_value = 0

    for x in range(INT_MIN, INT_MAX + 1):
        int_checked += 1
        lv = lhs_int(x)
        rv = rhs_int(x)
        dv = diff_sq_int(x)
        if lv == rv:
            int_passed += 1
        else:
            violations += 1
        if lv == dv:
            int_diff_sq_passed += 1
        else:
            violations += 1
        if (x**10 - 1) == (x - 1) * (x + 1) * rv:
            int_tenth_passed += 1
        else:
            violations += 1
        if lhs_int(-x) == lv:
            int_even_passed += 1
        else:
            violations += 1
        if lv > int_max_value:
            int_max_value = lv

    rng = random.Random(SEED)
    mod_passed_by_prime = {}
    mod_total_checked = 0
    mod_total_passed = 0
    mod_tenth_passed = 0

    for p in MOD_PRIMES:
        p_passed = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            x = rng.randrange(p)
            mod_total_checked += 1
            lv = lhs_mod(x, p)
            rv = rhs_mod(x, p)
            if lv == rv:
                p_passed += 1
                mod_total_passed += 1
            else:
                violations += 1
            if (pow(x, 10, p) - 1) % p == ((x * x - 1) * rv) % p:
                mod_tenth_passed += 1
            else:
                violations += 1
        mod_passed_by_prime[p] = p_passed

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9283] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9283",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_values_checked": int_checked,
        "int_values_passed": int_passed,
        "int_diff_sq_passed": int_diff_sq_passed,
        "int_tenth_passed": int_tenth_passed,
        "int_even_passed": int_even_passed,
        "int_max_value": int_max_value,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_passed_by_prime[101],
        "mod_1009_passed": mod_passed_by_prime[1009],
        "mod_10007_passed": mod_passed_by_prime[10007],
        "mod_total_checked": mod_total_checked,
        "mod_total_passed": mod_total_passed,
        "mod_tenth_passed": mod_tenth_passed,
        "violations": violations,
        "ok": violations == 0 and int_passed == 41 and mod_total_passed == 3000,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
