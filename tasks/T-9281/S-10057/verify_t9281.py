#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9281:
shifted sixth-power difference identity
(x + y)^6 - (x - y)^6 = 4*x*y*(3*x^4 + 10*x^2*y^2 + 3*y^4)
over exact integers [-10, 10]^2 and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9281
INT_MIN = -10
INT_MAX = 10
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def lhs_int(x: int, y: int) -> int:
    return (x + y) ** 6 - (x - y) ** 6


def rhs_int(x: int, y: int) -> int:
    return 4 * x * y * (3 * x**4 + 10 * x**2 * y**2 + 3 * y**4)


def factored_int(x: int, y: int) -> int:
    return 4 * x * y * (x**2 + 3 * y**2) * (3 * x**2 + y**2)


def expanded_int(x: int, y: int) -> int:
    return 12 * x**5 * y + 40 * x**3 * y**3 + 12 * x * y**5


def lhs_mod(x: int, y: int, p: int) -> int:
    return (pow(x + y, 6, p) - pow(x - y, 6, p)) % p


def rhs_mod(x: int, y: int, p: int) -> int:
    x2 = (x * x) % p
    y2 = (y * y) % p
    quartic = (3 * x2 * x2 + 10 * x2 * y2 + 3 * y2 * y2) % p
    return (4 * x * y * quartic) % p


def factored_mod(x: int, y: int, p: int) -> int:
    x2 = (x * x) % p
    y2 = (y * y) % p
    return (4 * x * y * ((x2 + 3 * y2) % p) * ((3 * x2 + y2) % p)) % p


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_passed = 0
    int_factored_passed = 0
    int_expanded_passed = 0
    int_swap_passed = 0
    int_neg_passed = 0
    int_max_abs_val = 0

    for x in range(INT_MIN, INT_MAX + 1):
        for y in range(INT_MIN, INT_MAX + 1):
            int_checked += 1
            lv = lhs_int(x, y)
            rv = rhs_int(x, y)
            fv = factored_int(x, y)
            ev = expanded_int(x, y)
            if lv == rv:
                int_passed += 1
            else:
                violations += 1
            if lv == fv:
                int_factored_passed += 1
            else:
                violations += 1
            if lv == ev:
                int_expanded_passed += 1
            else:
                violations += 1
            if lhs_int(y, x) == lv:
                int_swap_passed += 1
            else:
                violations += 1
            if lhs_int(-x, y) == -lv and lhs_int(x, -y) == -lv:
                int_neg_passed += 1
            else:
                violations += 1
            av = abs(lv)
            if av > int_max_abs_val:
                int_max_abs_val = av

    rng = random.Random(SEED)
    mod_passed_by_prime = {}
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
        mod_passed_by_prime[p] = p_passed

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9281] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9281",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_pairs_checked": int_checked,
        "int_pairs_passed": int_passed,
        "int_factored_passed": int_factored_passed,
        "int_expanded_passed": int_expanded_passed,
        "int_swap_passed": int_swap_passed,
        "int_neg_passed": int_neg_passed,
        "int_max_abs_value": int_max_abs_val,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_passed_by_prime[101],
        "mod_1009_passed": mod_passed_by_prime[1009],
        "mod_10007_passed": mod_passed_by_prime[10007],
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
