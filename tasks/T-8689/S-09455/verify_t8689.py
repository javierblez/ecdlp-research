#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8689:
Cyclotomic quartic factorization and sixth-power difference over Z and Z/pZ:
  (1) a^4 + a^2*b^2 + b^4 = (a^2 + a*b + b^2) * (a^2 - a*b + b^2)
  (2) a^6 - b^6 = (a - b) * (a + b) * (a^2 + a*b + b^2) * (a^2 - a*b + b^2)

Exhaustively checks all 61^2 = 3,721 exact integer pairs (a, b) in [-30, 30]^2
and 1,000 modular instances per identity per prime for p in {101, 1009, 10007}.
No named curves; no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time

SEED = 8689
INT_LO = -30
INT_HI = 30
PRIMES = (101, 1009, 10007)
MOD_PER_IDENTITY = 1000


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


def check_quartic_int(a: int, b: int) -> bool:
    lhs = a ** 4 + (a * a) * (b * b) + b ** 4
    rhs = (a * a + a * b + b * b) * (a * a - a * b + b * b)
    return lhs == rhs


def check_sixth_int(a: int, b: int) -> bool:
    lhs = a ** 6 - b ** 6
    rhs = (a - b) * (a + b) * (a * a + a * b + b * b) * (a * a - a * b + b * b)
    return lhs == rhs


def check_quartic_mod(a: int, b: int, p: int) -> bool:
    a2 = (a * a) % p
    b2 = (b * b) % p
    ab = (a * b) % p
    lhs = (a2 * a2 + a2 * b2 + b2 * b2) % p
    rhs = ((a2 + ab + b2) * (a2 - ab + b2)) % p
    return lhs == rhs


def check_sixth_mod(a: int, b: int, p: int) -> bool:
    a2 = (a * a) % p
    b2 = (b * b) % p
    ab = (a * b) % p
    lhs = (pow(a, 6, p) - pow(b, 6, p)) % p
    rhs = ((a - b) * (a + b) % p * (a2 + ab + b2) % p * (a2 - ab + b2)) % p
    return lhs == rhs


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exhaustive integer check over [-30, 30]^2
    int_pairs = 0
    int_quartic_passed = 0
    int_sixth_passed = 0

    for a in range(INT_LO, INT_HI + 1):
        for b in range(INT_LO, INT_HI + 1):
            int_pairs += 1
            if check_quartic_int(a, b):
                int_quartic_passed += 1
            else:
                violations += 1
            if check_sixth_int(a, b):
                int_sixth_passed += 1
            else:
                violations += 1

    # 2. Modular instances: 1,000 per identity per prime for p in {101, 1009, 10007}
    rng = random.Random(SEED)
    out = {
        "seed": SEED,
        "int_lo": INT_LO,
        "int_hi": INT_HI,
        "int_pairs_checked": int_pairs,
        "int_quartic_passed": int_quartic_passed,
        "int_sixth_passed": int_sixth_passed,
    }

    all_primes_ok = True
    mod_quartic_total = 0
    mod_sixth_total = 0

    for p in PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            all_primes_ok = False
            violations += 1

        q_pass = 0
        for _ in range(MOD_PER_IDENTITY):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if check_quartic_mod(a, b, p):
                q_pass += 1
            else:
                violations += 1

        s_pass = 0
        for _ in range(MOD_PER_IDENTITY):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if check_sixth_mod(a, b, p):
                s_pass += 1
            else:
                violations += 1

        out[f"p{p}_is_prime"] = p_ok
        out[f"p{p}_quartic_checked"] = MOD_PER_IDENTITY
        out[f"p{p}_quartic_passed"] = q_pass
        out[f"p{p}_sixth_checked"] = MOD_PER_IDENTITY
        out[f"p{p}_sixth_passed"] = s_pass
        mod_quartic_total += q_pass
        mod_sixth_total += s_pass

    out["all_primes_ok"] = all_primes_ok
    out["mod_quartic_total_passed"] = mod_quartic_total
    out["mod_sixth_total_passed"] = mod_sixth_total
    out["violations"] = violations

    elapsed = time.perf_counter() - t0
    print(f"T-8689 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
