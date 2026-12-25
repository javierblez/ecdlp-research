#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-8575:
3x3 determinant row-swap negation, Vandermonde factorization
  det3([[1,a,a^2],[1,b,b^2],[1,c,c^2]]) = (b-a)(c-a)(c-b),
and field vanishing criterion (det3 = 0 iff a=b or a=c or b=c).
Checks exact integer triples in [-10, 10]^3 (9,261 triples) and deterministic
modular instances over primes 101, 1009, 10007.
No named curves; no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time


def det3(r1, r2, r3):
    a11, a12, a13 = r1
    a21, a22, a23 = r2
    a31, a32, a33 = r3
    return (
        a11 * (a22 * a33 - a23 * a32)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31)
    )


def det3_mod(r1, r2, r3, p):
    return det3(r1, r2, r3) % p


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


def verify_exact_integers(bound=10):
    triples_tested = 0
    factor_passed = 0
    swap12_passed = 0
    swap23_passed = 0
    transpose_passed = 0
    zero_iff_dup_passed = 0
    distinct_count = 0
    duplicate_count = 0

    rng_vals = range(-bound, bound + 1)
    for a in rng_vals:
        r1 = (1, a, a * a)
        for b in rng_vals:
            r2 = (1, b, b * b)
            for c in rng_vals:
                r3 = (1, c, c * c)
                triples_tested += 1
                d = det3(r1, r2, r3)
                fac = (b - a) * (c - a) * (c - b)
                if d == fac:
                    factor_passed += 1
                if det3(r2, r1, r3) == -d:
                    swap12_passed += 1
                if det3(r1, r3, r2) == -d:
                    swap23_passed += 1
                if det3((1, 1, 1), (a, b, c), (a * a, b * b, c * c)) == d:
                    transpose_passed += 1
                has_dup = (a == b) or (a == c) or (b == c)
                if has_dup:
                    duplicate_count += 1
                else:
                    distinct_count += 1
                if (d == 0) == has_dup:
                    zero_iff_dup_passed += 1

    # Also test 500 deterministic general 3x3 integer matrices for row-swap & row-add invariance
    rng = random.Random(857501)
    gen_tested = 500
    gen_swap_ok = 0
    gen_rowadd_ok = 0
    gen_transpose_ok = 0
    for _ in range(gen_tested):
        r1 = tuple(rng.randint(-50, 50) for _ in range(3))
        r2 = tuple(rng.randint(-50, 50) for _ in range(3))
        r3 = tuple(rng.randint(-50, 50) for _ in range(3))
        k = rng.randint(-20, 20)
        d = det3(r1, r2, r3)
        if det3(r2, r1, r3) == -d and det3(r1, r3, r2) == -d and det3(r3, r2, r1) == -d:
            gen_swap_ok += 1
        r1_shifted = (r1[0] + k * r2[0], r1[1] + k * r2[1], r1[2] + k * r2[2])
        if det3(r1_shifted, r2, r3) == d:
            gen_rowadd_ok += 1
        t1 = (r1[0], r2[0], r3[0])
        t2 = (r1[1], r2[1], r3[1])
        t3 = (r1[2], r2[2], r3[2])
        if det3(t1, t2, t3) == d:
            gen_transpose_ok += 1

    return {
        "triples_tested": triples_tested,
        "factor_passed": factor_passed,
        "swap12_passed": swap12_passed,
        "swap23_passed": swap23_passed,
        "transpose_passed": transpose_passed,
        "zero_iff_dup_passed": zero_iff_dup_passed,
        "distinct_count": distinct_count,
        "duplicate_count": duplicate_count,
        "gen_tested": gen_tested,
        "gen_swap_ok": gen_swap_ok,
        "gen_rowadd_ok": gen_rowadd_ok,
        "gen_transpose_ok": gen_transpose_ok,
    }


def verify_mod_primes(primes=(101, 1009, 10007)):
    rng = random.Random(857502)
    total_triples = 0
    factor_ok = 0
    swap_ok = 0
    zero_iff_dup_ok = 0
    distinct_ok = 0
    dup_ok = 0
    gen_swap_total = 0
    gen_swap_ok = 0

    for p in primes:
        assert is_prime(p)
        # 2,000 deterministic random triples + 300 forced-duplicate triples per prime
        triples = [(rng.randrange(p), rng.randrange(p), rng.randrange(p)) for _ in range(2000)]
        for _ in range(100):
            x, y = rng.randrange(p), rng.randrange(p)
            triples.append((x, x, y))
        for _ in range(100):
            x, y = rng.randrange(p), rng.randrange(p)
            triples.append((x, y, x))
        for _ in range(100):
            x, y = rng.randrange(p), rng.randrange(p)
            triples.append((y, x, x))

        for a, b, c in triples:
            total_triples += 1
            r1 = (1, a, (a * a) % p)
            r2 = (1, b, (b * b) % p)
            r3 = (1, c, (c * c) % p)
            d = det3_mod(r1, r2, r3, p)
            fac = ((b - a) * (c - a) * (c - b)) % p
            if d == fac:
                factor_ok += 1
            if det3_mod(r2, r1, r3, p) == (-d) % p:
                swap_ok += 1
            has_dup = (a == b) or (a == c) or (b == c)
            if (d == 0) == has_dup:
                zero_iff_dup_ok += 1
                if has_dup:
                    dup_ok += 1
                else:
                    distinct_ok += 1

        # 500 general 3x3 modular matrices per prime
        for _ in range(500):
            gen_swap_total += 1
            r1 = tuple(rng.randrange(p) for _ in range(3))
            r2 = tuple(rng.randrange(p) for _ in range(3))
            r3 = tuple(rng.randrange(p) for _ in range(3))
            d = det3_mod(r1, r2, r3, p)
            if det3_mod(r2, r1, r3, p) == (-d) % p:
                gen_swap_ok += 1

    return {
        "primes_count": len(primes),
        "total_triples": total_triples,
        "factor_ok": factor_ok,
        "swap_ok": swap_ok,
        "zero_iff_dup_ok": zero_iff_dup_ok,
        "distinct_ok": distinct_ok,
        "dup_ok": dup_ok,
        "gen_swap_total": gen_swap_total,
        "gen_swap_ok": gen_swap_ok,
    }


def main():
    t0 = time.perf_counter()
    ex = verify_exact_integers(bound=10)
    md = verify_mod_primes((101, 1009, 10007))
    elapsed = time.perf_counter() - t0

    all_ok = (
        ex["factor_passed"] == ex["triples_tested"]
        and ex["swap12_passed"] == ex["triples_tested"]
        and ex["swap23_passed"] == ex["triples_tested"]
        and ex["transpose_passed"] == ex["triples_tested"]
        and ex["zero_iff_dup_passed"] == ex["triples_tested"]
        and ex["gen_swap_ok"] == ex["gen_tested"]
        and ex["gen_rowadd_ok"] == ex["gen_tested"]
        and ex["gen_transpose_ok"] == ex["gen_tested"]
        and md["factor_ok"] == md["total_triples"]
        and md["swap_ok"] == md["total_triples"]
        and md["zero_iff_dup_ok"] == md["total_triples"]
        and md["gen_swap_ok"] == md["gen_swap_total"]
    )

    result = {
        "task": "T-8575",
        "exact_triples_tested": ex["triples_tested"],
        "exact_factor_passed": ex["factor_passed"],
        "exact_swap12_passed": ex["swap12_passed"],
        "exact_swap23_passed": ex["swap23_passed"],
        "exact_transpose_passed": ex["transpose_passed"],
        "exact_zero_iff_dup_passed": ex["zero_iff_dup_passed"],
        "exact_distinct_count": ex["distinct_count"],
        "exact_duplicate_count": ex["duplicate_count"],
        "exact_gen_matrices_tested": ex["gen_tested"],
        "exact_gen_swap_passed": ex["gen_swap_ok"],
        "exact_gen_rowadd_passed": ex["gen_rowadd_ok"],
        "exact_gen_transpose_passed": ex["gen_transpose_ok"],
        "mod_primes_count": md["primes_count"],
        "mod_triples_tested": md["total_triples"],
        "mod_factor_passed": md["factor_ok"],
        "mod_swap_passed": md["swap_ok"],
        "mod_zero_iff_dup_passed": md["zero_iff_dup_ok"],
        "mod_distinct_passed": md["distinct_ok"],
        "mod_duplicate_passed": md["dup_ok"],
        "mod_gen_swap_tested": md["gen_swap_total"],
        "mod_gen_swap_passed": md["gen_swap_ok"],
        "no_named_curves": True,
        "no_security_claim": True,
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8575 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
