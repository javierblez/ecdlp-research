#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9031:
Difference of sixth powers factorization:
  a^6 - b^6 = (a - b) * (a + b) * (a^2 + a*b + b^2) * (a^2 - a*b + b^2).

Checks:
  - All 441 exact integer pairs (a, b) in [-10, 10]^2;
  - 1,000 seeded random modular pairs each modulo primes p in {101, 1009, 10007};
  - Intermediate cube/square decompositions and b = 1 cyclotomic specialization.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and
summary table + runtime on stderr. No named curves and no security claim.
"""
import json
import random
import sys
import time

SEED = 9031
INT_LO = -10
INT_HI = 10
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def is_prime(n):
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

    # 1. Exact integer grid [-10, 10]^2
    int_checked = 0
    int_passed = 0
    int_zero_pairs = 0
    for a in range(INT_LO, INT_HI + 1):
        for b in range(INT_LO, INT_HI + 1):
            int_checked += 1
            lhs = a**6 - b**6
            rhs = (a - b) * (a + b) * (a * a + a * b + b * b) * (a * a - a * b + b * b)
            cubes = (a**3 - b**3) * (a**3 + b**3)
            squares = (a * a - b * b) * (a**4 + a * a * b * b + b**4)
            if lhs == rhs and lhs == cubes and lhs == squares:
                int_passed += 1
            else:
                violations += 1
            if lhs == 0:
                int_zero_pairs += 1

    # Cyclotomic b = 1 integer check on [-10, 10]
    cyc_int_passed = 0
    for a in range(INT_LO, INT_HI + 1):
        lhs = a**6 - 1
        rhs = (a - 1) * (a + 1) * (a * a + a + 1) * (a * a - a + 1)
        if lhs == rhs:
            cyc_int_passed += 1
        else:
            violations += 1

    # 2. Seeded modular verification for primes 101, 1009, 10007
    rng = random.Random(SEED)
    out = {
        "task": "T-9031",
        "seed": SEED,
        "int_range_lo": INT_LO,
        "int_range_hi": INT_HI,
        "int_pairs_checked": int_checked,
        "int_pairs_passed": int_passed,
        "int_zero_pairs": int_zero_pairs,
        "int_cyclotomic_b1_passed": cyc_int_passed,
        "all_primes_ok": True,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "no_ecdlp_security_claim": True,
    }

    mod_total_checked = 0
    mod_total_passed = 0
    for p in MOD_PRIMES:
        p_ok = is_prime(p)
        if not p_ok:
            out["all_primes_ok"] = False
            violations += 1
        passed_p = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            lhs = (pow(a, 6, p) - pow(b, 6, p)) % p
            f1 = (a - b) % p
            f2 = (a + b) % p
            f3 = (a * a + a * b + b * b) % p
            f4 = (a * a - a * b + b * b) % p
            rhs = (f1 * f2 % p) * (f3 * f4 % p) % p
            cubes = ((pow(a, 3, p) - pow(b, 3, p)) * (pow(a, 3, p) + pow(b, 3, p))) % p
            if lhs == rhs and lhs == cubes:
                passed_p += 1
            else:
                violations += 1
        mod_total_checked += MOD_SAMPLES_PER_PRIME
        mod_total_passed += passed_p
        out[f"mod_{p}_prime_ok"] = p_ok
        out[f"mod_{p}_passed"] = passed_p
        out[f"mod_{p}_ok"] = (p_ok and passed_p == MOD_SAMPLES_PER_PRIME)

    ok = (
        violations == 0
        and int_passed == int_checked
        and cyc_int_passed == (INT_HI - INT_LO + 1)
        and mod_total_passed == mod_total_checked
        and out["all_primes_ok"]
    )

    out.update({
        "mod_total_checked": mod_total_checked,
        "mod_total_passed": mod_total_passed,
        "violations": violations,
        "ok": ok,
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"T-9031 verified in {elapsed:.4f}s: int={int_passed}/{int_checked}, "
        f"b=1={cyc_int_passed}/21, mod={mod_total_passed}/{mod_total_checked}, "
        f"ok={ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
