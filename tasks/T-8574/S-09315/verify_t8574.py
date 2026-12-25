#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-8574:
Closed-form finite power sums of squares, cubes, odd squares, and odd cubes over Z:
  1. 6 * sum_{k=1}^n k^2 = n(n+1)(2n+1)
  2. 4 * sum_{k=1}^n k^3 = (n(n+1))^2
  3. 3 * sum_{k=0}^{n-1} (2k+1)^2 = n(4n^2 - 1)
  4. sum_{k=0}^{n-1} (2k+1)^3 = n^2(2n^2 - 1)
Checks exact integer ranges n = 0..1000 (plus divisibility and Nicomachus identity)
and modular ranges modulo odd primes p in {101, 1009, 2029, 4099}.
No named curves; no ECDLP complexity or security claim.
"""

import json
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


def verify_exact_integers(n_max=1000):
    s1 = 0
    s2 = 0
    s3 = 0
    o2 = 0
    o3 = 0

    id_sq_ok = 0
    id_cu_ok = 0
    id_odd_sq_ok = 0
    id_odd_cu_ok = 0
    nicomachus_ok = 0
    divisibility_ok = 0

    for n in range(n_max + 1):
        if n > 0:
            s1 += n
            s2 += n * n
            s3 += n * n * n
            odd = 2 * (n - 1) + 1
            o2 += odd * odd
            o3 += odd * odd * odd

        rhs_sq = n * (n + 1) * (2 * n + 1)
        rhs_cu = (n * (n + 1)) ** 2
        rhs_odd_sq = n * (4 * n * n - 1)
        rhs_odd_cu = (n * n) * (2 * n * n - 1)

        if 6 * s2 == rhs_sq:
            id_sq_ok += 1
        if 4 * s3 == rhs_cu:
            id_cu_ok += 1
        if 3 * o2 == rhs_odd_sq:
            id_odd_sq_ok += 1
        if o3 == rhs_odd_cu:
            id_odd_cu_ok += 1
        if s3 == s1 * s1:
            nicomachus_ok += 1
        if (rhs_sq % 6 == 0) and (rhs_cu % 4 == 0) and (rhs_odd_sq % 3 == 0):
            divisibility_ok += 1

    return {
        "n_max": n_max,
        "count": n_max + 1,
        "sq_ok": id_sq_ok,
        "cu_ok": id_cu_ok,
        "odd_sq_ok": id_odd_sq_ok,
        "odd_cu_ok": id_odd_cu_ok,
        "nicomachus_ok": nicomachus_ok,
        "divisibility_ok": divisibility_ok,
    }


def verify_mod_primes(primes):
    total_checks = 0
    total_passed = 0
    inv_checks_passed = 0

    for p in primes:
        assert is_prime(p) and p > 3
        inv6 = pow(6, -1, p)
        inv4 = pow(4, -1, p)
        inv3 = pow(3, -1, p)

        s2 = 0
        s3 = 0
        o2 = 0
        o3 = 0
        for n in range(p + 1):
            if n > 0:
                s2 = (s2 + n * n) % p
                s3 = (s3 + n * n * n) % p
                odd = (2 * (n - 1) + 1) % p
                o2 = (o2 + odd * odd) % p
                o3 = (o3 + odd * odd * odd) % p

            rhs_sq = (n * (n + 1) * (2 * n + 1)) % p
            rhs_cu = pow(n * (n + 1), 2, p)
            rhs_odd_sq = (n * (4 * n * n - 1)) % p
            rhs_odd_cu = ((n * n) * (2 * n * n - 1)) % p

            cleared_ok = (
                (6 * s2) % p == rhs_sq
                and (4 * s3) % p == rhs_cu
                and (3 * o2) % p == rhs_odd_sq
                and o3 == rhs_odd_cu
            )
            divided_ok = (
                s2 == (rhs_sq * inv6) % p
                and s3 == (rhs_cu * inv4) % p
                and o2 == (rhs_odd_sq * inv3) % p
                and o3 == rhs_odd_cu
            )
            total_checks += 1
            if cleared_ok:
                total_passed += 1
            if divided_ok:
                inv_checks_passed += 1

    return {
        "primes_count": len(primes),
        "mod_checks_total": total_checks,
        "mod_cleared_passed": total_passed,
        "mod_divided_passed": inv_checks_passed,
    }


def main():
    t0 = time.perf_counter()
    ex = verify_exact_integers(n_max=1000)
    primes = (101, 1009, 2029, 4099)
    md = verify_mod_primes(primes)
    elapsed = time.perf_counter() - t0

    n_cnt = ex["count"]
    all_ok = (
        ex["sq_ok"] == n_cnt
        and ex["cu_ok"] == n_cnt
        and ex["odd_sq_ok"] == n_cnt
        and ex["odd_cu_ok"] == n_cnt
        and ex["nicomachus_ok"] == n_cnt
        and ex["divisibility_ok"] == n_cnt
        and md["mod_cleared_passed"] == md["mod_checks_total"]
        and md["mod_divided_passed"] == md["mod_checks_total"]
    )

    result = {
        "task": "T-8574",
        "exact_n_max": ex["n_max"],
        "exact_n_count": n_cnt,
        "exact_sum_squares_passed": ex["sq_ok"],
        "exact_sum_cubes_passed": ex["cu_ok"],
        "exact_sum_odd_squares_passed": ex["odd_sq_ok"],
        "exact_sum_odd_cubes_passed": ex["odd_cu_ok"],
        "exact_nicomachus_passed": ex["nicomachus_ok"],
        "exact_divisibility_passed": ex["divisibility_ok"],
        "mod_primes_count": md["primes_count"],
        "mod_checks_total": md["mod_checks_total"],
        "mod_cleared_passed": md["mod_cleared_passed"],
        "mod_divided_passed": md["mod_divided_passed"],
        "no_named_curves": True,
        "no_security_claim": True,
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8574 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
