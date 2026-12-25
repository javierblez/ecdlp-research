#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8822:
Pythagorean parametrization identity over Z and Z/pZ:
  (x^2 - y^2)^2 + (2*x*y)^2 = (x^2 + y^2)^2

Exhaustively checks all 61^2 = 3,721 exact integer pairs (x, y) in [-30, 30]^2
and 1,000 deterministic random modular pairs per prime for p in {101, 1009, 10007}
(plus unit-circle quotient checks where x^2 + y^2 != 0 mod p).
No named curves; no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time

SEED = 8822
INT_LO = -30
INT_HI = 30
PRIMES = (101, 1009, 10007)
MOD_TRIALS = 1000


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


def check_int(x: int, y: int) -> bool:
    x2 = x * x
    y2 = y * y
    lhs = (x2 - y2) ** 2 + (2 * x * y) ** 2
    rhs = (x2 + y2) ** 2
    return lhs == rhs


def check_mod(x: int, y: int, p: int):
    x2 = (x * x) % p
    y2 = (y * y) % p
    a = (x2 - y2) % p
    b = (2 * x * y) % p
    c = (x2 + y2) % p
    id_ok = ((a * a + b * b) % p) == ((c * c) % p)
    unit_checked = False
    unit_ok = True
    if c != 0:
        unit_checked = True
        inv_c = pow(c, -1, p)
        u = (a * inv_c) % p
        v = (b * inv_c) % p
        unit_ok = ((u * u + v * v) % p) == 1
    return id_ok, unit_checked, unit_ok


def main():
    t0 = time.perf_counter()
    violations = 0

    int_pairs = 0
    int_passed = 0
    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            int_pairs += 1
            if check_int(x, y):
                int_passed += 1
            else:
                violations += 1

    rng = random.Random(SEED)
    out = {
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_pairs_checked": int_pairs,
        "int_pairs_passed": int_passed,
    }

    all_primes_ok = True
    mod_total_checked = 0
    mod_total_passed = 0
    unit_total_checked = 0
    unit_total_passed = 0

    for p in PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            all_primes_ok = False
            violations += 1
        passed = 0
        u_chk = 0
        u_pass = 0
        for _ in range(MOD_TRIALS):
            x = rng.randrange(p)
            y = rng.randrange(p)
            id_ok, unit_checked, unit_ok = check_mod(x, y, p)
            if id_ok:
                passed += 1
            else:
                violations += 1
            if unit_checked:
                u_chk += 1
                if unit_ok:
                    u_pass += 1
                else:
                    violations += 1
        out[f"p{p}_is_prime"] = p_ok
        out[f"p{p}_checked"] = MOD_TRIALS
        out[f"p{p}_passed"] = passed
        out[f"p{p}_unit_checked"] = u_chk
        out[f"p{p}_unit_passed"] = u_pass
        mod_total_checked += MOD_TRIALS
        mod_total_passed += passed
        unit_total_checked += u_chk
        unit_total_passed += u_pass

    out["all_primes_ok"] = all_primes_ok
    out["mod_total_checked"] = mod_total_checked
    out["mod_total_passed"] = mod_total_passed
    out["unit_total_checked"] = unit_total_checked
    out["unit_total_passed"] = unit_total_passed
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all_primes_ok
        and int_passed == int_pairs
        and mod_total_passed == mod_total_checked
        and unit_total_passed == unit_total_checked
    )

    elapsed = time.perf_counter() - t0
    print(f"T-8822 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
