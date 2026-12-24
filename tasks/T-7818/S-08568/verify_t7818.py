#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7818: Wilson's theorem, factorial
range product, and unit-product criterion in ZMod p.

Checks all 25 primes p in [2..97] and composite non-examples n in [4..100],
emitting flat timing-free scalar ECDLP_RESULT_JSON. Pure finite-field algebra;
no named curve parameters and no ECDLP complexity or security claim.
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


def main() -> None:
    primes = [p for p in range(2, 98) if is_prime(p)]
    composites = [n for n in range(4, 101) if not is_prime(n)]

    violations = 0
    factorial_checks = 0
    ico_product_checks = 0
    unit_product_checks = 0
    nonzero_product_checks = 0
    divisibility_checks = 0
    composite_converse_checks = 0

    for p in primes:
        neg_one = (p - 1) % p

        # (1) Factorial check: (p - 1)! == -1 (mod p)
        fac = math.factorial(p - 1)
        factorial_checks += 1
        if fac % p != neg_one:
            violations += 1

        # (2) Range product over Ico 1 p: prod_{x=1}^{p-1} x == -1 (mod p)
        ico_prod_nat = 1
        ico_prod_mod = 1
        for x in range(1, p):
            ico_prod_nat *= x
            ico_prod_mod = (ico_prod_mod * x) % p
        ico_product_checks += 1
        if ico_prod_nat != fac or ico_prod_mod != neg_one:
            violations += 1

        # (3) Unit-group product over (Z/pZ)* == -1 (mod p)
        units = [u for u in range(p) if math.gcd(u, p) == 1]
        unit_prod = 1
        for u in units:
            unit_prod = (unit_prod * u) % p
        unit_product_checks += 1
        if len(units) != p - 1 or unit_prod != neg_one:
            violations += 1

        # (4) Nonzero elements product == -1 (mod p)
        nonzero_prod = 1
        for x in range(p):
            if x != 0:
                nonzero_prod = (nonzero_prod * x) % p
        nonzero_product_checks += 1
        if nonzero_prod != neg_one:
            violations += 1

        # (5) Divisibility: p | (p - 1)! + 1
        divisibility_checks += 1
        if (fac + 1) % p != 0:
            violations += 1

    # (6) Converse check on composites n in [4..100]: (n - 1)! != -1 (mod n)
    for n in composites:
        composite_converse_checks += 1
        if math.factorial(n - 1) % n == (n - 1):
            violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "prime_min": min(primes),
        "prime_max": max(primes),
        "factorial_checks": factorial_checks,
        "ico_product_checks": ico_product_checks,
        "unit_product_checks": unit_product_checks,
        "nonzero_product_checks": nonzero_product_checks,
        "divisibility_checks": divisibility_checks,
        "composite_converse_checks": composite_converse_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7818 Wilson/unit-product verifier: primes p in [2..97] and composites n in [4..100].")
    print(
        f"primes={len(primes)} composites={len(composites)} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
