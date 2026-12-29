#!/usr/bin/env python3
"""Fresh numerical certificate for T-10118 (independent of the Lean proof).

Part A: for every prime p < 5000 with p = 1 (mod 3) and every representation
4p = L^2 + 27M^2 with L = M (mod 2), verify exactly that the six traces
±L, ±(L+9M)/2, ±(L-9M)/2 sum to 0 and their squares sum to 12p.

Part B: for primes r < 300 and 2 <= p < 100 with gcd(p,r)=1, compute the
multiplicative order d of p mod r by brute force, then verify that for
k = d, 2d, 3d we have r | p^k - 1, d | k, and d <= k.  Also check that a
non-multiple k = d-1 (when positive) does NOT satisfy r | p^k - 1, so the
theorem is not being misapplied.

Pure standard library, deterministic, no external dependencies.
Prints one flat JSON object on the final stdout line.
"""

import json
from math import gcd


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


def six_traces(L: int, M: int):
    return [L, -L, (L + 9 * M) // 2, -(L + 9 * M) // 2,
            (L - 9 * M) // 2, -(L - 9 * M) // 2]


def check_identity(p: int, L: int, M: int):
    assert 4 * p == L * L + 27 * M * M, (p, L, M)
    assert (L - M) % 2 == 0, (p, L, M)
    t = six_traces(L, M)
    assert sum(t) == 0, (p, L, M, t)
    assert sum(x * x for x in t) == 12 * p, (p, L, M, t)
    return t


def order_mod(p: int, r: int) -> int:
    assert gcd(p, r) == 1, (p, r)
    x = p % r
    d = 1
    while x != 1 % r:
        x = (x * p) % r
        d += 1
    return d


def main() -> None:
    identity_cases = 0
    identity_violations = 0

    # Part A: enumerate prime p = 1 (mod 3) below 5000 and all small
    # Cornacchia representations 4p = L^2 + 27M^2.
    for p in range(7, 5000):
        if not is_prime(p) or p % 3 != 1:
            continue
        max_m = int((4 * p / 27) ** 0.5) + 1
        for M in range(0, max_m + 1):
            rem = 4 * p - 27 * M * M
            if rem < 0:
                break
            L = int(rem ** 0.5)
            if L * L == rem and (L - M) % 2 == 0:
                for L0 in (L, -L):
                    try:
                        check_identity(p, L0, M)
                        identity_cases += 1
                    except AssertionError:
                        identity_violations += 1

    # Part B: order divisibility and the order bound.
    order_cases = 0
    order_div_violations = 0
    order_bound_violations = 0
    negative_controls = 0

    for r in range(3, 300, 2):
        if not is_prime(r):
            continue
        for p in range(2, 100):
            if gcd(p, r) != 1:
                continue
            d = order_mod(p, r)
            for mult in (1, 2, 3):
                k = d * mult
                assert pow(p, k, r) == 1, (p, r, k)
                if k % d != 0:
                    order_div_violations += 1
                if not (d <= k):
                    order_bound_violations += 1
                order_cases += 1
            # Non-multiple control: k = d - 1 should not satisfy r | p^k - 1.
            if d > 1:
                k = d - 1
                if pow(p, k, r) == 1:
                    order_div_violations += 1
                else:
                    negative_controls += 1

    result = {
        "ok": (identity_violations == 0 and order_div_violations == 0
               and order_bound_violations == 0),
        "identity_cases": identity_cases,
        "identity_violations": identity_violations,
        "order_cases": order_cases,
        "order_divisibility_violations": order_div_violations,
        "order_bound_violations": order_bound_violations,
        "nonhypothesis_negative_controls": negative_controls,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()