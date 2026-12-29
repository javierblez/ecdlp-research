"""Python census of prime-order subgroup divisibility and the Hasse dichotomy on fixed synthetic prime fields.

Enumerates primes p in {1009, 20011, 40009} and admissible coefficient pairs (a,b)
in the fixed list (1,1),(2,3),(1,5),(0,1),(3,2),(5,7) with 4a^3 + 27b^2 not congruent
to 0 modulo p; computes #E = p + 1 + sum over x in F_p of chi(x^3 + a*x + b) with chi(0) = 0;
sets t = p + 1 - #E; verifies |t| <= 2*sqrt(p); factors #E; checks every prime divisor r of #E
satisfies r = #E or r <= #E/2; outputs a JSON table.
Deterministic pure Python, well under 90 seconds.
"""

import json
import math


def legendre_symbol(a, p):
    """Compute Legendre symbol (a/p) using Euler's criterion."""
    if a % p == 0:
        return 0
    ls = pow(a, (p - 1) // 2, p)
    return 1 if ls == 1 else -1


def count_points_character_sum(p, a, b):
    """Compute #E = p + 1 + sum chi(x^3 + a*x + b) for chi the Legendre symbol."""
    total = 0
    for x in range(p):
        x3_ax_b = (x**3 + a*x + b) % p
        if x3_ax_b == 0:
            chi = 0
        else:
            chi = legendre_symbol(x3_ax_b, p)
        total += chi
    return p + 1 + total


def prime_factors(n):
    """Return set of prime factors of n."""
    factors = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return factors


def main():
    primes = [1009, 20011, 40009]
    coeffs = [(1, 1), (2, 3), (1, 5), (0, 1), (3, 2), (5, 7)]

    results = []

    for p in primes:
        for a, b in coeffs:
            # Check 4a^3 + 27b^2 != 0 (mod p)
            if (4 * a**3 + 27 * b**2) % p == 0:
                continue

            # Compute #E via character sum
            E = count_points_character_sum(p, a, b)

            # Compute trace t
            t = p + 1 - E

            # Verify Hasse bound: |t| <= 2*sqrt(p)
            hasse_ok = abs(t) <= 2 * math.isqrt(p)

            # Factor #E and check prime divisor condition
            factors = prime_factors(E)
            divisor_ok = all(r == E or r <= E // 2 for r in factors)

            results.append({
                "p": p,
                "a": a,
                "b": b,
                "#E": E,
                "t": t,
                "hasse_bound_ok": hasse_ok,
                "prime_divisors": sorted(factors),
                "divisor_condition_ok": divisor_ok,
            })

    # Output JSON table to stdout
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()