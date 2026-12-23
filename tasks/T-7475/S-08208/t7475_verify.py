#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7475 (p = 2 mod 3 cube bijection).

Verifies the Bezout exponent identity, (x^3)^(2m+1) = x on all residues x
for 25 primes p = 2 mod 3 in [5,500], and |E_b(F_p)| = p + 1 for 5 values of
b per prime (125 supersingular j=0 curves).
"""
from __future__ import annotations

import json
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_curve(p: int, b: int) -> int:
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main() -> None:
    t0 = time.time()
    all_primes = [p for p in range(5, 501) if p % 3 == 2 and is_prime(p)]
    assert len(all_primes) >= 25
    idxs = sorted(set(i * len(all_primes) // 25 for i in range(25)))
    while len(idxs) < 25:
        for j in range(len(all_primes)):
            if j not in idxs:
                idxs.append(j)
                break
        idxs.sort()
    primes = [all_primes[i] for i in idxs[:25]]

    cube_checks = 0
    bezout_checks = 0
    curves_checked = 0
    order_ok = 0
    for p in primes:
        assert p % 3 == 2 and is_prime(p)
        m = (p - 2) // 3
        assert p == 3 * m + 2
        assert 3 * (2 * m + 1) - 2 * (p - 1) == 1
        bezout_checks += 1
        exp = 2 * m + 1
        for x in range(p):
            assert pow(pow(x, 3, p), exp, p) == x
            cube_checks += 1
        assert pow(p, 2, p + 1) == 1
        bvals = [b for b in range(1, 10) if b % p != 0][:5]
        assert len(bvals) == 5
        for b in bvals:
            assert count_curve(p, b) == p + 1
            curves_checked += 1
            order_ok += 1

    assert bezout_checks == 25
    assert curves_checked == 125 and order_ok == 125
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "primes_checked": len(primes),
        "bezout_checks": bezout_checks,
        "cube_inverse_checks": cube_checks,
        "curves_checked": curves_checked,
        "curves_order_p_plus_1": order_ok,
        "all_cube_bijections": True,
        "all_orders_supersingular": True,
        "p_squared_eq_1_mod_p_plus_1_all": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
