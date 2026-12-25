#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8749.

Verifies the four-sign square identity:
    (a + b + c)^2 + (a + b - c)^2 + (a - b + c)^2 + (-a + b + c)^2
        = 4 * (a^2 + b^2 + c^2)
exhaustively across all 41^3 = 68,921 integer triples (a, b, c) in [-20, 20]^3
(including non-negativity and equality-to-zero iff a = b = c = 0), and across
modular instances for primes p in {101, 1009, 10007} (2,000 deterministic random
triples + 3 boundary triples per prime = 6,009 modular triples).

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic identity verification; no named curves or complexity/security claims.
"""
import json
import random
import sys
import time


def lhs_int(a, b, c):
    s1 = a + b + c
    s2 = a + b - c
    s3 = a - b + c
    s4 = -a + b + c
    return s1 * s1 + s2 * s2 + s3 * s3 + s4 * s4


def rhs_int(a, b, c):
    return 4 * (a * a + b * b + c * c)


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

    # Part 1: Exhaustive integer triples in [-20, 20]^3
    int_checked = 0
    int_matched = 0
    int_nonneg_ok = 0
    int_zero_iff_ok = 0
    for a in range(-20, 21):
        for b in range(-20, 21):
            for c in range(-20, 21):
                int_checked += 1
                lv = lhs_int(a, b, c)
                rv = rhs_int(a, b, c)
                if lv == rv:
                    int_matched += 1
                else:
                    violations += 1
                if lv >= 0:
                    int_nonneg_ok += 1
                else:
                    violations += 1
                if (lv == 0) == (a == 0 and b == 0 and c == 0):
                    int_zero_iff_ok += 1
                else:
                    violations += 1

    # Part 2: Modular instances for primes 101, 1009, 10007
    rng = random.Random(8749)
    primes = (101, 1009, 10007)
    mod_per_prime = 2000
    mod_checked = 0
    mod_matched = 0
    per_prime_matched = {}

    for p in primes:
        if not is_prime(p):
            violations += 1
        pm_ok = 0
        triples = [(0, 0, 0), (1, 1, 1), (p - 1, p - 1, p - 1)]
        for _ in range(mod_per_prime):
            triples.append((rng.randrange(p), rng.randrange(p), rng.randrange(p)))
        for a, b, c in triples:
            mod_checked += 1
            if lhs_int(a, b, c) % p == rhs_int(a, b, c) % p:
                mod_matched += 1
                pm_ok += 1
            else:
                violations += 1
        per_prime_matched[p] = pm_ok

    ok = (
        violations == 0
        and int_checked == 68921
        and int_matched == int_checked
        and int_nonneg_ok == int_checked
        and int_zero_iff_ok == int_checked
        and mod_checked == 6009
        and mod_matched == mod_checked
    )
    out = {
        "task": "T-8749",
        "int_min": -20,
        "int_max": 20,
        "int_triples_checked": int_checked,
        "int_triples_matched": int_matched,
        "int_nonneg_ok": int_nonneg_ok,
        "int_zero_iff_ok": int_zero_iff_ok,
        "mod_primes_count": len(primes),
        "mod_101_matched": per_prime_matched[101],
        "mod_1009_matched": per_prime_matched[1009],
        "mod_10007_matched": per_prime_matched[10007],
        "mod_triples_checked": mod_checked,
        "mod_triples_matched": mod_matched,
        "seed": 8749,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8749 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
