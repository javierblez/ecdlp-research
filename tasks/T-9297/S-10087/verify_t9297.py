#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9297:
shifted sixth-power sum identity
(x + y)^6 + (x - y)^6 = 2*(x^6 + 15*x^4*y^2 + 15*x^2*y^4 + y^6)
over exact integers [-10, 10]^2 and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9297
INT_MIN = -10
INT_MAX = 10
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def lhs_int(x: int, y: int) -> int:
    return (x + y) ** 6 + (x - y) ** 6


def rhs_int(x: int, y: int) -> int:
    x2 = x * x
    y2 = y * y
    return 2 * (x2**3 + 15 * x2 * x2 * y2 + 15 * x2 * y2 * y2 + y2**3)


def factored_int(x: int, y: int) -> int:
    x2 = x * x
    y2 = y * y
    return 2 * (x2 + y2) * (x2 * x2 + 14 * x2 * y2 + y2 * y2)


def lhs_mod(x: int, y: int, p: int) -> int:
    return (pow(x + y, 6, p) + pow(x - y, 6, p)) % p


def rhs_mod(x: int, y: int, p: int) -> int:
    x2 = (x * x) % p
    y2 = (y * y) % p
    x4 = (x2 * x2) % p
    y4 = (y2 * y2) % p
    return (2 * (x4 * x2 + 15 * x4 * y2 + 15 * x2 * y4 + y4 * y2)) % p


def factored_mod(x: int, y: int, p: int) -> int:
    x2 = (x * x) % p
    y2 = (y * y) % p
    return (2 * (x2 + y2) * (x2 * x2 + 14 * x2 * y2 + y2 * y2)) % p


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_passed = 0
    int_factored_passed = 0
    int_swap_passed = 0
    int_even_passed = 0
    int_max_value = 0

    for x in range(INT_MIN, INT_MAX + 1):
        for y in range(INT_MIN, INT_MAX + 1):
            int_checked += 1
            lv = lhs_int(x, y)
            rv = rhs_int(x, y)
            fv = factored_int(x, y)
            if lv == rv:
                int_passed += 1
            else:
                violations += 1
            if lv == fv:
                int_factored_passed += 1
            else:
                violations += 1
            if lhs_int(y, x) == lv:
                int_swap_passed += 1
            else:
                violations += 1
            if lhs_int(-x, y) == lv and lhs_int(x, -y) == lv:
                int_even_passed += 1
            else:
                violations += 1
            if lv > int_max_value:
                int_max_value = lv

    rng = random.Random(SEED)
    mod_by_prime = {}
    mod_total_checked = 0
    mod_total_passed = 0
    mod_factored_passed = 0

    for p in MOD_PRIMES:
        p_passed = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            mod_total_checked += 1
            lv = lhs_mod(x, y, p)
            rv = rhs_mod(x, y, p)
            fv = factored_mod(x, y, p)
            if lv == rv:
                p_passed += 1
                mod_total_passed += 1
            else:
                violations += 1
            if lv == fv:
                mod_factored_passed += 1
            else:
                violations += 1
        mod_by_prime[p] = p_passed

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9297] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9297",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_pairs_checked": int_checked,
        "int_pairs_passed": int_passed,
        "int_factored_passed": int_factored_passed,
        "int_swap_passed": int_swap_passed,
        "int_even_passed": int_even_passed,
        "int_max_value": int_max_value,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_by_prime[101],
        "mod_1009_passed": mod_by_prime[1009],
        "mod_10007_passed": mod_by_prime[10007],
        "mod_total_checked": mod_total_checked,
        "mod_total_passed": mod_total_passed,
        "mod_factored_passed": mod_factored_passed,
        "violations": violations,
        "ok": violations == 0 and int_passed == 441 and mod_total_passed == 3000,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
