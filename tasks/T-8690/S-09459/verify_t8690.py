#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8690:
Three-variable variance identity and square-sum form over Z and Z/pZ:
  (1) 3*(x^2 + y^2 + z^2) - (x + y + z)^2 = (x - y)^2 + (y - z)^2 + (z - x)^2
  (2) (x + y + z)^2 + (x - y)^2 + (y - z)^2 + (z - x)^2 = 3*(x^2 + y^2 + z^2)

Exhaustively checks all 31^3 = 29,791 exact integer triples (x, y, z) in [-15, 15]^3
and 1,000 seeded modular triples per prime for p in {101, 1009, 10007}.
No named curves; no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time

SEED = 8690
INT_LO = -15
INT_HI = 15
PRIMES = (101, 1009, 10007)
MOD_PER_PRIME = 1000


def is_prime(n: int) -> bool:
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

    # 1. Exhaustive integer check over [-15, 15]^3
    int_checked = 0
    int_variance_passed = 0
    int_sqsum_passed = 0
    int_nonneg_passed = 0
    int_eq_count = 0

    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            for z in range(INT_LO, INT_HI + 1):
                int_checked += 1
                s1 = x + y + z
                s2 = x * x + y * y + z * z
                diffs = (x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2
                var_lhs = 3 * s2 - s1 * s1
                if var_lhs == diffs:
                    int_variance_passed += 1
                else:
                    violations += 1
                if s1 * s1 + diffs == 3 * s2:
                    int_sqsum_passed += 1
                else:
                    violations += 1
                if var_lhs >= 0:
                    int_nonneg_passed += 1
                else:
                    violations += 1
                if (var_lhs == 0) == (x == y == z):
                    if var_lhs == 0:
                        int_eq_count += 1
                else:
                    violations += 1

    # 2. Modular instances for primes 101, 1009, 10007 (1000 each)
    rng = random.Random(SEED)
    out = {
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_triples_checked": int_checked,
        "int_variance_passed": int_variance_passed,
        "int_sqsum_passed": int_sqsum_passed,
        "int_nonneg_passed": int_nonneg_passed,
        "int_equality_diag_count": int_eq_count,
    }

    all_primes_ok = True
    mod_total_checked = 0
    mod_variance_total = 0
    mod_sqsum_total = 0

    for p in PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            all_primes_ok = False
            violations += 1

        var_ok = 0
        sq_ok = 0
        for _ in range(MOD_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            s1 = (x + y + z) % p
            s2 = (x * x + y * y + z * z) % p
            diffs = ((x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2) % p
            if (3 * s2 - s1 * s1) % p == diffs:
                var_ok += 1
            else:
                violations += 1
            if (s1 * s1 + diffs) % p == (3 * s2) % p:
                sq_ok += 1
            else:
                violations += 1

        out[f"p{p}_is_prime"] = p_ok
        out[f"p{p}_checked"] = MOD_PER_PRIME
        out[f"p{p}_variance_passed"] = var_ok
        out[f"p{p}_sqsum_passed"] = sq_ok
        mod_total_checked += MOD_PER_PRIME
        mod_variance_total += var_ok
        mod_sqsum_total += sq_ok

    out["all_primes_ok"] = all_primes_ok
    out["mod_total_checked"] = mod_total_checked
    out["mod_variance_total_passed"] = mod_variance_total
    out["mod_sqsum_total_passed"] = mod_sqsum_total
    out["violations"] = violations

    elapsed = time.perf_counter() - t0
    print(f"T-8690 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
