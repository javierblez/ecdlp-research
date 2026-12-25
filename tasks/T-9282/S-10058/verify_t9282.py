#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9282:
Brahmagupta-Fibonacci two-square product identity and sign variants
(a^2 + b^2)*(c^2 + d^2) = (a*c - b*d)^2 + (a*d + b*c)^2
                        = (a*c + b*d)^2 + (a*d - b*c)^2
over exact integers a,b,c,d in [-5, 5] and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9282
INT_MIN = -5
INT_MAX = 5
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_sub_add_passed = 0
    int_add_sub_passed = 0
    int_variants_eq_passed = 0
    int_distinct_reps = 0
    int_max_value = 0

    vals = range(INT_MIN, INT_MAX + 1)
    for a in vals:
        a2 = a * a
        for b in vals:
            ab_sum = a2 + b * b
            for c in vals:
                c2 = c * c
                ac = a * c
                bc = b * c
                for d in vals:
                    int_checked += 1
                    lhs = ab_sum * (c2 + d * d)
                    bd = b * d
                    ad = a * d
                    u1 = ac - bd
                    v1 = ad + bc
                    u2 = ac + bd
                    v2 = ad - bc
                    rhs1 = u1 * u1 + v1 * v1
                    rhs2 = u2 * u2 + v2 * v2
                    if lhs == rhs1:
                        int_sub_add_passed += 1
                    else:
                        violations += 1
                    if lhs == rhs2:
                        int_add_sub_passed += 1
                    else:
                        violations += 1
                    if rhs1 == rhs2:
                        int_variants_eq_passed += 1
                    else:
                        violations += 1
                    if {abs(u1), abs(v1)} != {abs(u2), abs(v2)}:
                        int_distinct_reps += 1
                    if lhs > int_max_value:
                        int_max_value = lhs

    rng = random.Random(SEED)
    mod_sub_add_by_prime = {}
    mod_add_sub_by_prime = {}
    mod_total_checked = 0
    mod_sub_add_passed = 0
    mod_add_sub_passed = 0

    for p in MOD_PRIMES:
        p_sub = 0
        p_add = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = rng.randrange(p)
            d = rng.randrange(p)
            mod_total_checked += 1
            lhs = ((a * a + b * b) % p) * ((c * c + d * d) % p) % p
            u1 = (a * c - b * d) % p
            v1 = (a * d + b * c) % p
            u2 = (a * c + b * d) % p
            v2 = (a * d - b * c) % p
            rhs1 = (u1 * u1 + v1 * v1) % p
            rhs2 = (u2 * u2 + v2 * v2) % p
            if lhs == rhs1:
                p_sub += 1
                mod_sub_add_passed += 1
            else:
                violations += 1
            if lhs == rhs2:
                p_add += 1
                mod_add_sub_passed += 1
            else:
                violations += 1
        mod_sub_add_by_prime[p] = p_sub
        mod_add_sub_by_prime[p] = p_add

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9282] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9282",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_quads_checked": int_checked,
        "int_sub_add_passed": int_sub_add_passed,
        "int_add_sub_passed": int_add_sub_passed,
        "int_variants_eq_passed": int_variants_eq_passed,
        "int_distinct_unordered_abs_reps": int_distinct_reps,
        "int_max_value": int_max_value,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_sub_add_passed": mod_sub_add_by_prime[101],
        "mod_101_add_sub_passed": mod_add_sub_by_prime[101],
        "mod_1009_sub_add_passed": mod_sub_add_by_prime[1009],
        "mod_1009_add_sub_passed": mod_add_sub_by_prime[1009],
        "mod_10007_sub_add_passed": mod_sub_add_by_prime[10007],
        "mod_10007_add_sub_passed": mod_add_sub_by_prime[10007],
        "mod_total_checked": mod_total_checked,
        "mod_sub_add_passed": mod_sub_add_passed,
        "mod_add_sub_passed": mod_add_sub_passed,
        "violations": violations,
        "ok": (
            violations == 0
            and int_sub_add_passed == 14641
            and int_add_sub_passed == 14641
            and mod_sub_add_passed == 3000
            and mod_add_sub_passed == 3000
        ),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
