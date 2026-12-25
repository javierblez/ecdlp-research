#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8688:
Three-variable cubic sign identity over Z and Z/pZ:
  (x + y + z)^3 - (x + y - z)^3 - (x - y + z)^3 - (-x + y + z)^3 = 24 * x * y * z

Checks all 41^3 = 68,921 exact integer triples (x, y, z) in [-20, 20]^3 and
deterministic modular instances across primes p in {101, 1009, 10007}.
No named curves; no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time

SEED = 8688
INT_LO = -20
INT_HI = 20
PRIMES = (101, 1009, 10007)
MOD_RANDOM_PER_PRIME = 2000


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


def cubic_sign_lhs(x: int, y: int, z: int) -> int:
    return (
        (x + y + z) ** 3
        - (x + y - z) ** 3
        - (x - y + z) ** 3
        - (-x + y + z) ** 3
    )


def cubic_sign_lhs_mod(x: int, y: int, z: int, p: int) -> int:
    t1 = pow((x + y + z) % p, 3, p)
    t2 = pow((x + y - z) % p, 3, p)
    t3 = pow((x - y + z) % p, 3, p)
    t4 = pow((-x + y + z) % p, 3, p)
    return (t1 - t2 - t3 - t4) % p


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exhaustive exact integer check over [-20, 20]^3
    int_checked = 0
    int_passed = 0
    int_div24_passed = 0
    int_zero_factor_checked = 0
    int_zero_factor_passed = 0
    int_diag_checked = 0
    int_diag_passed = 0

    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            for z in range(INT_LO, INT_HI + 1):
                int_checked += 1
                lhs = cubic_sign_lhs(x, y, z)
                rhs = 24 * x * y * z
                if lhs == rhs:
                    int_passed += 1
                else:
                    violations += 1
                if lhs % 24 == 0:
                    int_div24_passed += 1
                else:
                    violations += 1
                if x == 0 or y == 0 or z == 0:
                    int_zero_factor_checked += 1
                    if lhs == 0:
                        int_zero_factor_passed += 1
                    else:
                        violations += 1
                if x == y == z:
                    int_diag_checked += 1
                    if lhs == 24 * (x ** 3):
                        int_diag_passed += 1
                    else:
                        violations += 1

    # 2. Modular instances across primes p in {101, 1009, 10007}
    rng = random.Random(SEED)
    out = {
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_triples_checked": int_checked,
        "int_triples_passed": int_passed,
        "int_div24_passed": int_div24_passed,
        "int_zero_factor_checked": int_zero_factor_checked,
        "int_zero_factor_passed": int_zero_factor_passed,
        "int_diag_checked": int_diag_checked,
        "int_diag_passed": int_diag_passed,
    }

    mod_total_checked = 0
    mod_total_passed = 0
    all_primes_ok = True

    for p in PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            all_primes_ok = False
            violations += 1

        # Deterministic boundary + random triples mod p
        p_checked = 0
        p_passed = 0
        boundary = [
            (0, 0, 0),
            (1, 1, 1),
            (p - 1, p - 1, p - 1),
            (1, p - 1, 2),
            (0, 17 % p, 42 % p),
            ((p - 1) // 2, (p + 1) // 2, 3 % p),
        ]
        for x, y, z in boundary:
            p_checked += 1
            lhs = cubic_sign_lhs_mod(x, y, z, p)
            rhs = (24 * x * y * z) % p
            if lhs == rhs:
                p_passed += 1
            else:
                violations += 1

        for _ in range(MOD_RANDOM_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            p_checked += 1
            lhs = cubic_sign_lhs_mod(x, y, z, p)
            rhs = (24 * x * y * z) % p
            if lhs == rhs:
                p_passed += 1
            else:
                violations += 1

        out[f"p{p}_is_prime"] = p_ok
        out[f"p{p}_checked"] = p_checked
        out[f"p{p}_passed"] = p_passed
        mod_total_checked += p_checked
        mod_total_passed += p_passed

    out["all_primes_ok"] = all_primes_ok
    out["mod_total_checked"] = mod_total_checked
    out["mod_total_passed"] = mod_total_passed
    out["violations"] = violations

    elapsed = time.perf_counter() - t0
    print(f"T-8688 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
