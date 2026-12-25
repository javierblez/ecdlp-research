#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8928:
Difference of fourth powers factorization a^4 - b^4 = (a - b)*(a + b)*(a^2 + b^2)
over exact integer pairs [-25, 25]^2 and Z/pZ for p in {101, 1009, 10007} (1000 seeded pairs each).
"""

import json
import random
import sys
import time

SEED = 8928
INT_MIN = -25
INT_MAX = 25
PRIMES = (101, 1009, 10007)
MOD_PAIRS_PER_PRIME = 1000


def verify_int_grid(lo: int, hi: int) -> dict:
    checked = 0
    factor_violations = 0
    sq_split_violations = 0
    zero_iff_violations = 0
    zero_pairs = 0

    for a in range(lo, hi + 1):
        a2 = a * a
        a4 = a2 * a2
        for b in range(lo, hi + 1):
            checked += 1
            b2 = b * b
            b4 = b2 * b2
            lhs = a4 - b4
            rhs = (a - b) * (a + b) * (a2 + b2)
            if lhs != rhs:
                factor_violations += 1
            if lhs != (a2 - b2) * (a2 + b2):
                sq_split_violations += 1
            is_zero = (lhs == 0)
            eq_pm = (a == b or a == -b)
            if is_zero:
                zero_pairs += 1
            if is_zero != eq_pm:
                zero_iff_violations += 1

    return {
        "int_pairs_checked": checked,
        "int_factor_violations": factor_violations,
        "int_sq_split_violations": sq_split_violations,
        "int_zero_pairs": zero_pairs,
        "int_zero_iff_violations": zero_iff_violations,
    }


def verify_modular_prime(p: int, n_pairs: int, rng: random.Random) -> dict:
    checked = 0
    factor_violations = 0
    sq_split_violations = 0
    minus_one_violations = 0

    for _ in range(n_pairs):
        a = rng.randrange(p)
        b = rng.randrange(p)
        checked += 1

        a2 = (a * a) % p
        b2 = (b * b) % p
        lhs = (a2 * a2 - b2 * b2) % p
        rhs = ((a - b) * (a + b) * (a2 + b2)) % p
        if lhs != rhs:
            factor_violations += 1
        if lhs != ((a2 - b2) * (a2 + b2)) % p:
            sq_split_violations += 1
        if (a2 * a2 - 1) % p != ((a - 1) * (a + 1) * (a2 + 1)) % p:
            minus_one_violations += 1

    return {
        f"mod_{p}_pairs_checked": checked,
        f"mod_{p}_factor_violations": factor_violations,
        f"mod_{p}_sq_split_violations": sq_split_violations,
        f"mod_{p}_minus_one_violations": minus_one_violations,
    }


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    result = {
        "task_id": "T-8928",
        "seed": SEED,
        "int_min": INT_MIN,
        "int_max": INT_MAX,
        "mod_pairs_per_prime": MOD_PAIRS_PER_PRIME,
    }

    int_res = verify_int_grid(INT_MIN, INT_MAX)
    result.update(int_res)

    total_mod_checked = 0
    total_mod_violations = 0
    for p in PRIMES:
        mres = verify_modular_prime(p, MOD_PAIRS_PER_PRIME, rng)
        result.update(mres)
        total_mod_checked += mres[f"mod_{p}_pairs_checked"]
        total_mod_violations += (
            mres[f"mod_{p}_factor_violations"]
            + mres[f"mod_{p}_sq_split_violations"]
            + mres[f"mod_{p}_minus_one_violations"]
        )

    total_int_violations = (
        int_res["int_factor_violations"]
        + int_res["int_sq_split_violations"]
        + int_res["int_zero_iff_violations"]
    )
    total_violations = total_int_violations + total_mod_violations

    result["mod_total_pairs_checked"] = total_mod_checked
    result["mod_total_violations"] = total_mod_violations
    result["total_violations"] = total_violations
    result["all_passed"] = total_violations == 0

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8928] int_pairs_checked={int_res['int_pairs_checked']} "
        f"mod_total_pairs_checked={total_mod_checked} "
        f"total_violations={total_violations} elapsed={elapsed:.4f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if total_violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
