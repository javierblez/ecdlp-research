#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9299:
four-factor Heron-type quartic identity
(a+b+c)*(a+b-c)*(a-b+c)*(-a+b+c) = 2*(a^2*b^2+b^2*c^2+c^2*a^2) - (a^4+b^4+c^4)
over exact integer triples [-10, 10]^3 and Z/pZ for p in {101, 1009, 10007}.
"""

import json
import random
import sys
import time

SEED = 9299
INT_MIN = -10
INT_MAX = 10
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_passed = 0
    int_diff_sq_passed = 0
    int_zero_count = 0
    int_max_abs = 0

    vals = tuple(range(INT_MIN, INT_MAX + 1))
    for a in vals:
        a2 = a * a
        a4 = a2 * a2
        for b in vals:
            b2 = b * b
            b4 = b2 * b2
            a2b2 = a2 * b2
            for c in vals:
                int_checked += 1
                c2 = c * c
                lhs = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)
                rhs = 2 * (a2b2 + b2 * c2 + c2 * a2) - (a4 + b4 + c2 * c2)
                dsq = 4 * a2b2 - (a2 + b2 - c2) ** 2
                if lhs == rhs:
                    int_passed += 1
                else:
                    violations += 1
                if lhs == dsq:
                    int_diff_sq_passed += 1
                else:
                    violations += 1
                if lhs == 0:
                    int_zero_count += 1
                av = abs(lhs)
                if av > int_max_abs:
                    int_max_abs = av

    rng = random.Random(SEED)
    mod_by_prime = {}
    mod_total_checked = 0
    mod_total_passed = 0

    for p in MOD_PRIMES:
        p_passed = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = rng.randrange(p)
            mod_total_checked += 1
            lhs = ((a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)) % p
            a2 = (a * a) % p
            b2 = (b * b) % p
            c2 = (c * c) % p
            rhs = (2 * (a2 * b2 + b2 * c2 + c2 * a2) - (a2 * a2 + b2 * b2 + c2 * c2)) % p
            if lhs == rhs:
                p_passed += 1
                mod_total_passed += 1
            else:
                violations += 1
        mod_by_prime[p] = p_passed

    elapsed_s = time.perf_counter() - t0
    print(f"[verify_t9299] elapsed_s={elapsed_s:.6f}", file=sys.stderr)

    result = {
        "task": "T-9299",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "int_triples_checked": int_checked,
        "int_triples_passed": int_passed,
        "int_diff_sq_passed": int_diff_sq_passed,
        "int_zero_count": int_zero_count,
        "int_max_abs_value": int_max_abs,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "mod_101_passed": mod_by_prime[101],
        "mod_1009_passed": mod_by_prime[1009],
        "mod_10007_passed": mod_by_prime[10007],
        "mod_total_checked": mod_total_checked,
        "mod_total_passed": mod_total_passed,
        "violations": violations,
        "ok": violations == 0 and int_passed == 9261 and mod_total_passed == 3000,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
