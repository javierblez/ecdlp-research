#!/usr/bin/env python3
"""Verify literal-minimum prime-twist obstructions for even k in [52, 80].

For every even k from 52 to 80:
  1. Find the literal smallest c == 3 (mod 6) such that p = 2^k - c is prime.
  2. Compute the six j=0 sextic-twist orders p + 1 - t using the CM
     representation 4p = A^2 + 27 B^2, obtained from Cornacchia's
     representation p = x^2 + 3 y^2.
  3. Test all six orders for primality and, for composite orders at the
     literal c, record an explicit nontrivial factor.
  4. Scan c = 3 (mod 6) upward for the first prime p whose sextic-twist
     family contains a prime order, and report the gap from the literal c.

The script also validates the twist-order formula against brute-force point
counts on small primes, cross-checks k=52,56,60 with prior verified values,
and prints one compact JSON object on the final stdout line.
"""

import json
import math

import gmpy2
import sympy as sp


def is_prime(n):
    n = int(n)
    if n < 2:
        return False
    return bool(gmpy2.is_prime(n, 25))


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:limit + 1:i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES = primes_up_to(100000)


def pollard_rho(n):
    if n % 2 == 0:
        return 2
    for c in range(1, 100):
        x, y, d = 2, 2, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError("Pollard rho failed for n=%d" % n)


def nontrivial_factor(n):
    for q in SMALL_PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            return q
    return pollard_rho(n)


def cornacchia_3(p):
    """Return positive x, y with x^2 + 3 y^2 = p for prime p == 1 (mod 3)."""
    s = int(sp.sqrt_mod(-3, p))
    for r in (s, p - s):
        a, b = p, r
        while b * b > p:
            a, b = b, a % b
        x = b
        rem = p - x * x
        if rem % 3 == 0:
            y = sp.integer_nthroot(rem // 3, 2)
            if y[1]:
                return x, y[0]
    raise RuntimeError("Cornacchia failed for p=%d" % p)


def trace_AB(p):
    """Return A == 1 (mod 3), B > 0 with A^2 + 27 B^2 = 4p."""
    x, y = cornacchia_3(p)
    u, v = x + y, 2 * y  # pi = u + v*omega has norm p
    for uu, vv in ((u, v), (-v, u - v), (v - u, -u)):
        if vv % 3 == 0:
            A = 2 * uu - vv
            B = vv // 3
            if A % 3 == 2:
                A, B = -A, -B
            assert A % 3 == 1
            assert A * A + 27 * B * B == 4 * p
            return A, abs(B)
    raise RuntimeError("Eisenstein associate with v divisible by 3 not found")


def twist_orders(p):
    A, B = trace_AB(p)
    traces = [
        A,
        (A - 9 * B) // 2,
        (-A - 9 * B) // 2,
        -A,
        (-A + 9 * B) // 2,
        (A + 9 * B) // 2,
    ]
    assert all((p + 1 - t) > 0 for t in traces)
    return sorted(p + 1 - t for t in traces)


def brute_twist_orders(p):
    counts = set()
    for b in range(1, p):
        cnt = 1
        for x in range(p):
            v = (x * x * x + b) % p
            if v == 0:
                cnt += 1
            elif pow(v, (p - 1) // 2, p) == 1:
                cnt += 2
        counts.add(cnt)
    return sorted(counts)


def validate_small():
    checked = 0
    for p in sp.primerange(7, 300):
        if p % 3 == 1:
            assert twist_orders(p) == brute_twist_orders(p), p
            checked += 1
    assert checked >= 20
    return checked


def next_prime_p(k, c):
    while True:
        p = (1 << k) - c
        if is_prime(p):
            return c, p
        c += 6


def census_row(k):
    literal_c, literal_p = next_prime_p(k, 3)
    literal_orders = twist_orders(literal_p)
    literal_flags = [is_prime(o) for o in literal_orders]

    # Explicit factors certify composite orders at the literal minimum.
    literal_factors = [None if f else nontrivial_factor(o)
                       for o, f in zip(literal_orders, literal_flags)]
    for o, f in zip(literal_orders, literal_factors):
        if f is not None:
            assert 1 < f < o and o % f == 0

    if any(literal_flags):
        first_c, first_p = literal_c, literal_p
        first_orders, first_flags = literal_orders, literal_flags
    else:
        c = literal_c + 6
        while True:
            c, p = next_prime_p(k, c)
            orders = twist_orders(p)
            flags = [is_prime(o) for o in orders]
            if any(flags):
                first_c, first_p = c, p
                first_orders, first_flags = orders, flags
                break
            c += 6

    # Cross-validate primality decisions with a second implementation.
    for n in literal_orders + first_orders:
        assert bool(sp.isprime(n)) == is_prime(n)

    gap = first_c - literal_c
    return {
        "k": k,
        "literal_c": literal_c,
        "literal_p": str(literal_p),
        "literal_orders": [str(o) for o in literal_orders],
        "literal_prime_flags": literal_flags,
        "literal_factors": [str(f) if f is not None else None
                            for f in literal_factors],
        "literal_has_prime_twist": any(literal_flags),
        "first_prime_twist_c": first_c,
        "first_prime_twist_p": str(first_p),
        "first_prime_twist_orders": [str(o) for o in first_orders],
        "first_prime_twist_prime_flags": first_flags,
        "first_prime_twist_prime_orders": [
            str(o) for o, f in zip(first_orders, first_flags) if f
        ],
        "gap": gap,
        "gap_ge_500": gap >= 500,
    }


def main():
    validated = validate_small()
    rows = [census_row(k) for k in range(52, 81, 2)]

    by_k = {row["k"]: row for row in rows}
    # Prior verified cross-check values from S-11523 (T-10524).
    expected = {52: (183, 669), 56: (27, 93), 60: (93, 399)}
    for k, (lit, first) in expected.items():
        assert by_k[k]["literal_c"] == lit
        assert by_k[k]["first_prime_twist_c"] == first

    literal_obstructions = [
        row["k"] for row in rows
        if not row["literal_has_prime_twist"]
    ]
    gap_ge_500_ks = [row["k"] for row in rows if row["gap_ge_500"]]
    gap_max = max(row["gap"] for row in rows)

    result = {
        "ok": True,
        "range": "even k in [52,80]",
        "small_prime_validation_count": validated,
        "crosscheck_k_52_56_60": True,
        "literal_obstruction_all_15": len(literal_obstructions) == len(rows),
        "literal_obstruction_count": len(literal_obstructions),
        "gap_ge_500_ks": gap_ge_500_ks,
        "gap_ge_500_count": len(gap_ge_500_ks),
        "max_gap": gap_max,
        "hypothesis_supported": (
            len(literal_obstructions) == len(rows) and len(gap_ge_500_ks) == 0
        ),
        "rows": rows,
    }
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
