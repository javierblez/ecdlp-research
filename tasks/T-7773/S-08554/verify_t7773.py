#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-7773 (ECDLP.R984.H1).

Checks, over synthetic short Weierstrass curves y^2 = x^3 + a*x + b over
small odd prime fields F_p and all quadratic-twist parameters d:
  (1) exact fiber complementarity:
      #{y : d1*y^2 = r} + #{y : d*y^2 = r} = 2  for every r in F_p,
  (2) exact curve/twist order sum:
      #E(F_p) + #E^d(F_p) = 2*p + 2,
  (3) trace negation t(E) + t(E^d) = 0.

The script is deterministic and emits one flat timing-free JSON object.
"""

import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return False
        f += 2
    return True


def nonsquares(p: int):
    squares = {(x * x) % p for x in range(p)}
    return [d for d in range(1, p) if d not in squares]


def fiber_table(p: int, d: int):
    table = [0] * p
    for y in range(p):
        r = (d * y * y) % p
        table[r] += 1
    return table


def curve_count(p: int, a: int, b: int, fib):
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += fib[rhs]
    return total


def main() -> None:
    exhaustive_primes = [3, 5, 7, 11, 13, 17, 19]
    sampled_primes = [23, 29, 31, 37, 41, 43, 53, 101, 1009]

    fibers_checked = 0
    fiber_failures = 0
    curves_checked = 0
    nonsingular_curves_checked = 0
    singular_curves_checked = 0
    order_failures = 0
    trace_failures = 0
    primes_checked = 0

    # Exhaustive over all curves and all nonsquare d on small odd primes.
    for p in exhaustive_primes:
        assert p % 2 == 1 and is_prime(p)
        primes_checked += 1
        fib1 = fiber_table(p, 1)
        dlist = nonsquares(p)
        fibd_cache = {d: fiber_table(p, d) for d in dlist}
        for r in range(p):
            for d in dlist:
                fibers_checked += 1
                if fib1[r] + fibd_cache[d][r] != 2:
                    fiber_failures += 1
        for a in range(p):
            for b in range(p):
                n1 = curve_count(p, a, b, fib1)
                disc = (4 * a * a * a + 27 * b * b) % p
                for d in dlist:
                    nd = curve_count(p, a, b, fibd_cache[d])
                    curves_checked += 1
                    if disc != 0:
                        nonsingular_curves_checked += 1
                    else:
                        singular_curves_checked += 1
                    if n1 + nd != 2 * p + 2:
                        order_failures += 1
                    t1 = p + 1 - n1
                    td = p + 1 - nd
                    if t1 + td != 0:
                        trace_failures += 1

    # Deterministic synthetic curves on larger odd primes, all nonsquare d.
    for p in sampled_primes:
        assert p % 2 == 1 and is_prime(p)
        primes_checked += 1
        fib1 = fiber_table(p, 1)
        dlist = nonsquares(p)
        fibd_cache = {d: fiber_table(p, d) for d in dlist}
        for r in range(p):
            for d in dlist:
                fibers_checked += 1
                if fib1[r] + fibd_cache[d][r] != 2:
                    fiber_failures += 1
        # Three deterministic nonsingular short Weierstrass curves per prime.
        selected = []
        k = 0
        while len(selected) < 3:
            a = (17 * k + 5) % p
            b = (29 * k + 11) % p
            disc = (4 * a * a * a + 27 * b * b) % p
            if disc != 0:
                selected.append((a, b))
            k += 1
        for a, b in selected:
            n1 = curve_count(p, a, b, fib1)
            for d in dlist:
                nd = curve_count(p, a, b, fibd_cache[d])
                curves_checked += 1
                nonsingular_curves_checked += 1
                if n1 + nd != 2 * p + 2:
                    order_failures += 1
                if (p + 1 - n1) + (p + 1 - nd) != 0:
                    trace_failures += 1

    ok = (
        fiber_failures == 0
        and order_failures == 0
        and trace_failures == 0
        and nonsingular_curves_checked > 0
    )
    result = {
        "ok": ok,
        "primes_checked": primes_checked,
        "exhaustive_primes": exhaustive_primes,
        "sampled_primes": sampled_primes,
        "fibers_checked": fibers_checked,
        "fiber_failures": fiber_failures,
        "curves_checked": curves_checked,
        "nonsingular_curves_checked": nonsingular_curves_checked,
        "singular_curves_checked": singular_curves_checked,
        "order_failures": order_failures,
        "trace_failures": trace_failures,
        "all_exhaustive_small_curves": True,
        "deterministic": True,
        "timing_omitted": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
