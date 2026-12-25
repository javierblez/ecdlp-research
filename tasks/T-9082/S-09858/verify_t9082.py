#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9082:
Parallelogram square identity (x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2)
over exact integers [-40, 40]^2 and modular prime rings F_p for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9082
INT_MIN = -40
INT_MAX = 40
PRIMES = (101, 1009, 10007)
MOD_SAMPLES = 1000


def main() -> None:
    t0 = time.perf_counter()

    int_total = 0
    int_pass = 0
    pol_int_pass = 0
    even_int_pass = 0
    max_int_lhs = 0
    violations = 0

    for x in range(INT_MIN, INT_MAX + 1):
        for y in range(INT_MIN, INT_MAX + 1):
            int_total += 1
            lhs = (x + y) ** 2 + (x - y) ** 2
            rhs = 2 * (x * x + y * y)
            if lhs == rhs:
                int_pass += 1
            else:
                violations += 1
            if lhs > max_int_lhs:
                max_int_lhs = lhs
            if lhs % 2 == 0:
                even_int_pass += 1
            else:
                violations += 1
            pol_lhs = (x + y) ** 2 - (x - y) ** 2
            pol_rhs = 4 * x * y
            if pol_lhs == pol_rhs:
                pol_int_pass += 1
            else:
                violations += 1

    rng = random.Random(SEED)
    mod_total = 0
    mod_pass = 0
    per_prime_pass = {}

    for p in PRIMES:
        p_pass = 0
        for _ in range(MOD_SAMPLES):
            x = rng.randrange(p)
            y = rng.randrange(p)
            mod_total += 1
            lhs = (pow(x + y, 2, p) + pow(x - y, 2, p)) % p
            rhs = (2 * (pow(x, 2, p) + pow(y, 2, p))) % p
            if lhs == rhs:
                p_pass += 1
                mod_pass += 1
            else:
                violations += 1
            pol_lhs = (pow(x + y, 2, p) - pow(x - y, 2, p)) % p
            pol_rhs = (4 * x * y) % p
            if pol_lhs != pol_rhs:
                violations += 1
        per_prime_pass[p] = p_pass

    elapsed_s = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9082 elapsed: {elapsed_s:.6f}s\n")

    result = {
        "task_id": "T-9082",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_pairs_checked": int_total,
        "int_pairs_passed": int_pass,
        "int_polarization_passed": pol_int_pass,
        "int_even_passed": even_int_pass,
        "int_max_lhs": max_int_lhs,
        "mod_samples_per_prime": MOD_SAMPLES,
        "mod_pairs_checked": mod_total,
        "mod_pairs_passed": mod_pass,
        "mod_101_passed": per_prime_pass[101],
        "mod_1009_passed": per_prime_pass[1009],
        "mod_10007_passed": per_prime_pass[10007],
        "violations": violations,
        "ok": (
            violations == 0
            and int_pass == int_total == 6561
            and pol_int_pass == int_total
            and even_int_pass == int_total
            and mod_pass == mod_total == 3000
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
