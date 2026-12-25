#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8929:
Shifted fourth-power difference (x + y)^4 - (x - y)^4 = 8*x*y*(x^2 + y^2)
over exact integer pairs [-20, 20]^2 and Z/pZ for p in {101, 1009, 10007} (1000 seeded pairs each).
"""

import json
import random
import sys
import time

SEED = 8929
INT_MIN = -20
INT_MAX = 20
PRIMES = (101, 1009, 10007)
MOD_PAIRS_PER_PRIME = 1000


def verify_int_grid(lo: int, hi: int) -> dict:
    checked = 0
    diff_violations = 0
    sum_violations = 0
    zero_iff_violations = 0
    zero_pairs = 0

    for x in range(lo, hi + 1):
        x2 = x * x
        for y in range(lo, hi + 1):
            checked += 1
            y2 = y * y
            p4 = (x + y) ** 4
            m4 = (x - y) ** 4
            lhs = p4 - m4
            rhs = 8 * x * y * (x2 + y2)
            if lhs != rhs:
                diff_violations += 1
            if p4 + m4 != 2 * (x2 * x2 + 6 * x2 * y2 + y2 * y2):
                sum_violations += 1
            is_zero = (lhs == 0)
            axis_zero = (x == 0 or y == 0)
            if is_zero:
                zero_pairs += 1
            if is_zero != axis_zero:
                zero_iff_violations += 1

    return {
        "int_pairs_checked": checked,
        "int_diff_violations": diff_violations,
        "int_sum_violations": sum_violations,
        "int_zero_pairs": zero_pairs,
        "int_zero_iff_violations": zero_iff_violations,
    }


def verify_modular_prime(p: int, n_pairs: int, rng: random.Random) -> dict:
    checked = 0
    diff_violations = 0
    sum_violations = 0

    for _ in range(n_pairs):
        x = rng.randrange(p)
        y = rng.randrange(p)
        checked += 1

        p4 = pow(x + y, 4, p)
        m4 = pow(x - y, 4, p)
        x2 = (x * x) % p
        y2 = (y * y) % p
        if (p4 - m4) % p != (8 * x * y * (x2 + y2)) % p:
            diff_violations += 1
        if (p4 + m4) % p != (2 * (x2 * x2 + 6 * x2 * y2 + y2 * y2)) % p:
            sum_violations += 1

    return {
        f"mod_{p}_pairs_checked": checked,
        f"mod_{p}_diff_violations": diff_violations,
        f"mod_{p}_sum_violations": sum_violations,
    }


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    result = {
        "task_id": "T-8929",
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
            mres[f"mod_{p}_diff_violations"]
            + mres[f"mod_{p}_sum_violations"]
        )

    total_int_violations = (
        int_res["int_diff_violations"]
        + int_res["int_sum_violations"]
        + int_res["int_zero_iff_violations"]
    )
    total_violations = total_int_violations + total_mod_violations

    result["mod_total_pairs_checked"] = total_mod_checked
    result["mod_total_violations"] = total_mod_violations
    result["total_violations"] = total_violations
    result["all_passed"] = total_violations == 0

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8929] int_pairs_checked={int_res['int_pairs_checked']} "
        f"mod_total_pairs_checked={total_mod_checked} "
        f"total_violations={total_violations} elapsed={elapsed:.4f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if total_violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
