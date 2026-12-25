#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8979:
Square of pairwise product sum identity:
  (x*y + y*z + z*x)^2 = x^2*y^2 + y^2*z^2 + z^2*x^2 + 2*x*y*z*(x + y + z).

Checks:
  - All 21^3 = 9,261 exact integer triples (x, y, z) in [-10, 10]^3,
    including zero-sum triples where x + y + z = 0;
  - 1,000 seeded random modular triples each for primes p in {101, 1009, 10007}
    (3,000 modular triples total).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
No named curves and no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8979
INT_BOUND = 10
MOD_PRIMES = (101, 1009, 10007)
MOD_TRIALS_PER_PRIME = 1000


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def main():
    t0 = time.perf_counter()
    violations = 0

    int_total = 0
    int_ok = 0
    zero_sum_total = 0
    zero_sum_ok = 0
    for x in range(-INT_BOUND, INT_BOUND + 1):
        for y in range(-INT_BOUND, INT_BOUND + 1):
            for z in range(-INT_BOUND, INT_BOUND + 1):
                int_total += 1
                lhs = (x * y + y * z + z * x) ** 2
                sq_sum = x * x * y * y + y * y * z * z + z * z * x * x
                rhs = sq_sum + 2 * x * y * z * (x + y + z)
                if lhs == rhs:
                    int_ok += 1
                else:
                    violations += 1
                if x + y + z == 0:
                    zero_sum_total += 1
                    if lhs == sq_sum:
                        zero_sum_ok += 1
                    else:
                        violations += 1

    rng = random.Random(SEED)
    mod_total = 0
    mod_ok = 0
    per_prime_ok = {}
    for p in MOD_PRIMES:
        if not is_prime(p):
            violations += 1
        p_ok = 0
        for _ in range(MOD_TRIALS_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            mod_total += 1
            lhs = pow((x * y + y * z + z * x) % p, 2, p)
            rhs = (
                (x * x * y * y + y * y * z * z + z * z * x * x
                 + 2 * x * y * z * (x + y + z))
                % p
            )
            if lhs == rhs:
                mod_ok += 1
                p_ok += 1
            else:
                violations += 1
        per_prime_ok[p] = p_ok

    all_ok = (
        violations == 0
        and int_total == (2 * INT_BOUND + 1) ** 3
        and int_ok == int_total
        and zero_sum_ok == zero_sum_total
        and mod_total == len(MOD_PRIMES) * MOD_TRIALS_PER_PRIME
        and mod_ok == mod_total
    )

    out = {
        "task": "T-8979",
        "seed": SEED,
        "int_bound": INT_BOUND,
        "int_triples_total": int_total,
        "int_triples_ok": int_ok,
        "zero_sum_triples_total": zero_sum_total,
        "zero_sum_triples_ok": zero_sum_ok,
        "mod_primes_total": len(MOD_PRIMES),
        "mod_trials_per_prime": MOD_TRIALS_PER_PRIME,
        "mod_triples_total": mod_total,
        "mod_triples_ok": mod_ok,
        "mod_101_ok": per_prime_ok[101],
        "mod_1009_ok": per_prime_ok[1009],
        "mod_10007_ok": per_prime_ok[10007],
        "no_named_curves": True,
        "no_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8979 verification in {elapsed:.4f}s; "
        f"int={int_ok}/{int_total}, zero_sum={zero_sum_ok}/{zero_sum_total}, "
        f"mod={mod_ok}/{mod_total}, violations={violations}, ok={all_ok}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
