#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8927:
Quartic cyclotomic factorization x^4 + x^2 + 1 = (x^2 + x + 1) * (x^2 - x + 1)
over exact integers [-50, 50] and Z/pZ for p in {101, 1009, 10007} (1000 seeded samples each).
"""

import json
import random
import sys
import time

SEED = 8927
INT_MIN = -50
INT_MAX = 50
PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def verify_int_range(lo: int, hi: int) -> dict:
    checked = 0
    factor_violations = 0
    diff_sq_violations = 0
    sixth_power_violations = 0
    pos_factor_violations = 0
    nontrivial_count = 0
    nontrivial_violations = 0

    for x in range(lo, hi + 1):
        checked += 1
        lhs = x**4 + x**2 + 1
        f_plus = x**2 + x + 1
        f_minus = x**2 - x + 1
        rhs = f_plus * f_minus
        if lhs != rhs:
            factor_violations += 1
        if lhs != (x**2 + 1) ** 2 - x**2:
            diff_sq_violations += 1
        if x**6 - 1 != (x - 1) * (x + 1) * f_plus * f_minus:
            sixth_power_violations += 1
        if not (f_plus > 0 and f_minus > 0):
            pos_factor_violations += 1
        if abs(x) >= 2:
            nontrivial_count += 1
            if not (f_plus >= 3 and f_minus >= 3):
                nontrivial_violations += 1

    return {
        "int_checked": checked,
        "int_factor_violations": factor_violations,
        "int_diff_sq_violations": diff_sq_violations,
        "int_sixth_power_violations": sixth_power_violations,
        "int_pos_factor_violations": pos_factor_violations,
        "int_nontrivial_ge2_checked": nontrivial_count,
        "int_nontrivial_ge2_violations": nontrivial_violations,
    }


def verify_modular_prime(p: int, n_samples: int, rng: random.Random) -> dict:
    checked = 0
    factor_violations = 0
    diff_sq_violations = 0
    sixth_power_violations = 0
    homog_violations = 0

    for _ in range(n_samples):
        x = rng.randrange(p)
        y = rng.randrange(p)
        checked += 1

        x2 = (x * x) % p
        x4 = (x2 * x2) % p
        lhs = (x4 + x2 + 1) % p
        f_plus = (x2 + x + 1) % p
        f_minus = (x2 - x + 1) % p
        rhs = (f_plus * f_minus) % p
        if lhs != rhs:
            factor_violations += 1

        diff_sq = ((x2 + 1) * (x2 + 1) - x2) % p
        if lhs != diff_sq:
            diff_sq_violations += 1

        x6_minus_1 = (pow(x, 6, p) - 1) % p
        rhs6 = ((x - 1) * (x + 1) * f_plus * f_minus) % p
        if x6_minus_1 != rhs6:
            sixth_power_violations += 1

        y2 = (y * y) % p
        y4 = (y2 * y2) % p
        xy = (x * y) % p
        hlhs = (x4 + x2 * y2 + y4) % p
        hrhs = ((x2 + xy + y2) * (x2 - xy + y2)) % p
        if hlhs != hrhs:
            homog_violations += 1

    return {
        f"mod_{p}_checked": checked,
        f"mod_{p}_factor_violations": factor_violations,
        f"mod_{p}_diff_sq_violations": diff_sq_violations,
        f"mod_{p}_sixth_power_violations": sixth_power_violations,
        f"mod_{p}_homog_violations": homog_violations,
    }


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    result = {
        "task_id": "T-8927",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
    }

    int_res = verify_int_range(INT_MIN, INT_MAX)
    result.update(int_res)

    total_mod_checked = 0
    total_mod_violations = 0
    for p in PRIMES:
        mres = verify_modular_prime(p, MOD_SAMPLES_PER_PRIME, rng)
        result.update(mres)
        total_mod_checked += mres[f"mod_{p}_checked"]
        total_mod_violations += (
            mres[f"mod_{p}_factor_violations"]
            + mres[f"mod_{p}_diff_sq_violations"]
            + mres[f"mod_{p}_sixth_power_violations"]
            + mres[f"mod_{p}_homog_violations"]
        )

    total_int_violations = (
        int_res["int_factor_violations"]
        + int_res["int_diff_sq_violations"]
        + int_res["int_sixth_power_violations"]
        + int_res["int_pos_factor_violations"]
        + int_res["int_nontrivial_ge2_violations"]
    )
    total_violations = total_int_violations + total_mod_violations

    result["mod_total_checked"] = total_mod_checked
    result["mod_total_violations"] = total_mod_violations
    result["total_violations"] = total_violations
    result["all_passed"] = total_violations == 0

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8927] int_checked={int_res['int_checked']} "
        f"mod_total_checked={total_mod_checked} "
        f"total_violations={total_violations} elapsed={elapsed:.4f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if total_violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
