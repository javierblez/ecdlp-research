#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8521:
Telescoping product identity (x - 1) * prod_{i=0}^{n-1} (1 + x^(2^i)) = x^(2^n) - 1
over exact integers Z and modulo odd primes p in {101, 1009, 2029, 4099},
including exact quotient checks when x != 1.
"""

import json
import sys
import time

ODD_PRIMES = (101, 1009, 2029, 4099)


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


def prod_p_int(x: int, n: int) -> int:
    """Exact recursive product prod_{i=0}^{n-1} (1 + x^(2^i)) over Z."""
    acc = 1
    term = x
    for _ in range(n):
        acc *= 1 + term
        term *= term
    return acc


def prod_p_mod(x: int, n: int, p: int) -> int:
    """Exact recursive product prod_{i=0}^{n-1} (1 + x^(2^i)) mod p."""
    acc = 1
    term = x % p
    for _ in range(n):
        acc = (acc * (1 + term)) % p
        term = (term * term) % p
    return acc


def main() -> None:
    t0 = time.perf_counter()

    # 1. Exact arbitrary-precision integer checks: x in [-10, 10], n in [0, 8]
    int_identity_ok = 0
    int_quotient_ok = 0
    int_geom_sum_ok = 0
    int_at_one_ok = 0
    int_at_neg_one_ok = 0

    for x in range(-10, 11):
        for n in range(9):
            pn = prod_p_int(x, n)
            lhs = (x - 1) * pn
            rhs = x ** (1 << n) - 1
            assert lhs == rhs
            int_identity_ok += 1

            if x != 1:
                assert rhs % (x - 1) == 0
                assert pn == rhs // (x - 1)
                int_quotient_ok += 1
            else:
                assert pn == (1 << n)
                int_at_one_ok += 1

            if x == -1 and n >= 1:
                assert pn == 0
                int_at_neg_one_ok += 1

            if n <= 6:
                geom = sum(x ** k for k in range(1 << n))
                assert pn == geom
                int_geom_sum_ok += 1

    # 2. Modular checks over odd primes p in {101, 1009, 2029, 4099} for n in [0, 12]
    mod_identity_ok = 0
    mod_quotient_ok = 0
    mod_at_one_ok = 0
    mod_at_neg_one_ok = 0
    primes_verified = 0

    for p in ODD_PRIMES:
        assert is_prime(p) and p % 2 == 1
        # Test every residue for p=101, and 200 evenly spaced residues (incl. 0, 1, p-1) for larger primes
        if p == 101:
            xs = list(range(p))
        else:
            step = p // 197
            xs_set = {0, 1, p - 1}
            for k in range(197):
                xs_set.add((k * step) % p)
            xs = sorted(xs_set)

        for x in xs:
            for n in range(13):
                pn = prod_p_mod(x, n, p)
                lhs = ((x - 1) * pn) % p
                rhs = (pow(x, 1 << n, p) - 1) % p
                assert lhs == rhs
                mod_identity_ok += 1

                if x != 1:
                    inv_xm1 = pow((x - 1) % p, -1, p)
                    assert pn == (rhs * inv_xm1) % p
                    mod_quotient_ok += 1
                else:
                    assert pn == pow(2, n, p)
                    mod_at_one_ok += 1

                if x == p - 1 and n >= 1:
                    assert pn == 0
                    mod_at_neg_one_ok += 1
        primes_verified += 1

    res = {
        "int_identity_checks_ok": int_identity_ok,
        "int_quotient_checks_ok": int_quotient_ok,
        "int_geom_sum_checks_ok": int_geom_sum_ok,
        "int_at_one_checks_ok": int_at_one_ok,
        "int_at_neg_one_checks_ok": int_at_neg_one_ok,
        "odd_primes_verified": primes_verified,
        "mod_identity_checks_ok": mod_identity_ok,
        "mod_quotient_checks_ok": mod_quotient_ok,
        "mod_at_one_checks_ok": mod_at_one_ok,
        "mod_at_neg_one_checks_ok": mod_at_neg_one_ok,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified telescoping power-of-two product: {int_identity_ok} exact integer checks "
        f"({int_quotient_ok} quotients), {mod_identity_ok} modular checks across {primes_verified} "
        f"odd primes ({mod_quotient_ok} field quotients), 0 violations in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
