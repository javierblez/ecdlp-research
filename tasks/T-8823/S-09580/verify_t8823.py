#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8823:
Alternating cubic difference identity
    (x - y)^3 + (y - z)^3 + (z - x)^3 = 3 * (x - y) * (y - z) * (z - x)
over exact integers x, y, z in [-15, 15] (all 31^3 = 29,791 triples) and
modular rings Z/pZ for p in {101, 1009, 10007} (1,000 random triples each).

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic ring identity verification; no named curves and no ECDLP
complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8823
INT_LO = -15
INT_HI = 15
MOD_PRIMES = (101, 1009, 10007)
MOD_TRIALS_PER_PRIME = 1000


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


def alt_lhs(x, y, z):
    return (x - y) ** 3 + (y - z) ** 3 + (z - x) ** 3


def alt_rhs(x, y, z):
    return 3 * (x - y) * (y - z) * (z - x)


def main():
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_ok = 0
    int_cyclic_ok = 0
    int_antisym_ok = 0
    int_coinc_ok = 0

    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            for z in range(INT_LO, INT_HI + 1):
                int_checked += 1
                lhs = alt_lhs(x, y, z)
                rhs = alt_rhs(x, y, z)
                if lhs == rhs:
                    int_ok += 1
                else:
                    violations += 1
                if alt_lhs(y, z, x) == lhs:
                    int_cyclic_ok += 1
                else:
                    violations += 1
                if alt_lhs(y, x, z) == -lhs:
                    int_antisym_ok += 1
                else:
                    violations += 1
                if x == y or y == z or z == x:
                    if lhs == 0:
                        int_coinc_ok += 1
                    else:
                        violations += 1

    rng = random.Random(SEED)
    mod_checked_total = 0
    mod_ok_total = 0
    out = {
        "task": "T-8823",
        "seed": SEED,
        "int_range_min": INT_LO,
        "int_range_max": INT_HI,
        "int_triples_checked": int_checked,
        "int_triples_ok": int_ok,
        "int_cyclic_ok": int_cyclic_ok,
        "int_antisym_ok": int_antisym_ok,
        "int_coincidence_zero_ok": int_coinc_ok,
        "mod_trials_per_prime": MOD_TRIALS_PER_PRIME,
        "no_named_curves": True,
        "no_security_claim": True,
    }

    for p in MOD_PRIMES:
        p_is_prime = is_prime(p)
        if not p_is_prime:
            violations += 1
        p_ok = 0
        for _ in range(MOD_TRIALS_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            lhs = (pow(x - y, 3, p) + pow(y - z, 3, p) + pow(z - x, 3, p)) % p
            rhs = (3 * (x - y) * (y - z) * (z - x)) % p
            mod_checked_total += 1
            if lhs == rhs:
                p_ok += 1
                mod_ok_total += 1
            else:
                violations += 1
        out[f"mod_{p}_prime_ok"] = p_is_prime
        out[f"mod_{p}_triples_ok"] = p_ok

    out.update({
        "mod_triples_checked": mod_checked_total,
        "mod_triples_ok": mod_ok_total,
        "violations": violations,
        "ok": (
            violations == 0
            and int_ok == int_checked
            and mod_ok_total == mod_checked_total
        ),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8823 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
