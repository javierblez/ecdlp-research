#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8750.

Verifies the fifth-power difference and sum factorizations:
    a^5 - b^5 = (a - b) * (a^4 + a^3*b + a^2*b^2 + a*b^3 + b^4)
    a^5 + b^5 = (a + b) * (a^4 - a^3*b + a^2*b^2 - a*b^3 + b^4)
exhaustively across all 41^2 = 1,681 integer pairs (a, b) in [-20, 20]^2
(plus non-negativity of both quartic factors and the 10th-power product)
and across modular instances for primes p in {101, 1009, 10007} (1,000
deterministic random pairs per identity per prime = 6,000 modular checks).

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic identity verification; no named curves or complexity/security claims.
"""
import json
import random
import sys
import time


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


def q_plus(a, b):
    return a**4 + a**3 * b + a**2 * b**2 + a * b**3 + b**4


def q_minus(a, b):
    return a**4 - a**3 * b + a**2 * b**2 - a * b**3 + b**4


def main():
    t0 = time.perf_counter()
    violations = 0

    # Part 1: Exhaustive integer pairs in [-20, 20]^2
    int_pairs_checked = 0
    int_sub_matched = 0
    int_add_matched = 0
    int_tenth_matched = 0
    int_quartic_nonneg = 0

    for a in range(-20, 21):
        for b in range(-20, 21):
            int_pairs_checked += 1
            qp = q_plus(a, b)
            qm = q_minus(a, b)
            if a**5 - b**5 == (a - b) * qp:
                int_sub_matched += 1
            else:
                violations += 1
            if a**5 + b**5 == (a + b) * qm:
                int_add_matched += 1
            else:
                violations += 1
            if a**10 - b**10 == (a - b) * (a + b) * qp * qm:
                int_tenth_matched += 1
            else:
                violations += 1
            if qp >= 0 and qm >= 0:
                int_quartic_nonneg += 1
            else:
                violations += 1

    # Part 2: Modular instances for primes 101, 1009, 10007 (1,000 each identity per prime)
    rng = random.Random(8750)
    primes = (101, 1009, 10007)
    per_id_per_prime = 1000
    mod_sub_total = 0
    mod_add_total = 0
    out = {
        "task": "T-8750",
        "int_min": -20,
        "int_max": 20,
        "int_pairs_checked": int_pairs_checked,
        "int_sub_matched": int_sub_matched,
        "int_add_matched": int_add_matched,
        "int_tenth_matched": int_tenth_matched,
        "int_quartic_nonneg": int_quartic_nonneg,
        "mod_primes_count": len(primes),
        "mod_per_identity_per_prime": per_id_per_prime,
        "seed": 8750,
    }

    for p in primes:
        if not is_prime(p):
            violations += 1
        sub_ok = 0
        add_ok = 0
        for _ in range(per_id_per_prime):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (pow(a, 5, p) - pow(b, 5, p)) % p == ((a - b) * q_plus(a, b)) % p:
                sub_ok += 1
                mod_sub_total += 1
            else:
                violations += 1
        for _ in range(per_id_per_prime):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if (pow(a, 5, p) + pow(b, 5, p)) % p == ((a + b) * q_minus(a, b)) % p:
                add_ok += 1
                mod_add_total += 1
            else:
                violations += 1
        out[f"mod_{p}_sub_matched"] = sub_ok
        out[f"mod_{p}_add_matched"] = add_ok

    ok = (
        violations == 0
        and int_pairs_checked == 1681
        and int_sub_matched == 1681
        and int_add_matched == 1681
        and int_tenth_matched == 1681
        and int_quartic_nonneg == 1681
        and mod_sub_total == 3000
        and mod_add_total == 3000
    )
    out.update({
        "mod_sub_total_matched": mod_sub_total,
        "mod_add_total_matched": mod_add_total,
        "mod_total_checks": mod_sub_total + mod_add_total,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8750 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
