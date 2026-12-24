#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7839: Fermat two-square theorem,
Brahmagupta-Fibonacci product closure, mod-4 obstruction, and exact prime-factor
parity criterion across all n in [0..2000] and all primes p <= 1000.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure number theory; no named
curves and no ECDLP complexity or security claim.
"""
import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def find_two_squares(n: int):
    r = math.isqrt(n)
    for a in range(r + 1):
        rem = n - a * a
        b = math.isqrt(rem)
        if b * b == rem:
            return (a, b)
    return None


def prime_factor_criterion(n: int) -> bool:
    if n == 0:
        return True
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            exp = 0
            while m % d == 0:
                m //= d
                exp += 1
            if d % 4 == 3 and (exp % 2 == 1):
                return False
        d += 1
    if m > 1 and m % 4 == 3:
        return False
    return True


def main() -> None:
    violations = 0

    n_max = 2000
    representable_count = 0
    nonrepresentable_count = 0
    mod4_three_checked = 0
    reps = {}

    for n in range(n_max + 1):
        rep = find_two_squares(n)
        crit = prime_factor_criterion(n)
        if (rep is not None) != crit:
            violations += 1
        if rep is not None:
            representable_count += 1
            reps[n] = rep
            if rep[0] * rep[0] + rep[1] * rep[1] != n:
                violations += 1
        else:
            nonrepresentable_count += 1
        if n % 4 == 3:
            mod4_three_checked += 1
            if rep is not None:
                violations += 1

    # Check all primes p <= 1000
    primes = [p for p in range(2, 1001) if is_prime(p)]
    primes_mod4_ne3 = 0
    primes_mod4_eq3 = 0
    for p in primes:
        rep = find_two_squares(p)
        if p % 4 != 3:
            primes_mod4_ne3 += 1
            if rep is None or rep[0] * rep[0] + rep[1] * rep[1] != p:
                violations += 1
        else:
            primes_mod4_eq3 += 1
            if rep is not None:
                violations += 1

    # Check Brahmagupta-Fibonacci product closure on first 40 representable integers
    small_reps = sorted(reps.keys())[:40]
    product_closure_checks = 0
    for m in small_reps:
        a, b = reps[m]
        for n in small_reps:
            c, d = reps[n]
            u = abs(a * c - b * d)
            v = a * d + b * c
            product_closure_checks += 1
            if u * u + v * v != m * n:
                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "integers_checked": n_max + 1,
        "representable_count": representable_count,
        "nonrepresentable_count": nonrepresentable_count,
        "mod4_three_checked": mod4_three_checked,
        "primes_checked": len(primes),
        "primes_mod4_ne3": primes_mod4_ne3,
        "primes_mod4_eq3": primes_mod4_eq3,
        "product_closure_checks": product_closure_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7839 Fermat two-square verifier: n in [0..2000], primes p <= 1000.")
    print(
        f"n_checked={n_max + 1} rep={representable_count} primes={len(primes)} "
        f"prod_checks={product_closure_checks} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
