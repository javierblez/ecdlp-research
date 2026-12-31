#!/usr/bin/env python3
"""Literal-minimum prime-twist obstruction census for even k in [52,80].

Pure-stdlib. Finds for each even k the literal smallest c = 3 (mod 6) such that
p = 2^k - c is prime (p = 1 mod 3 automatically for even k).  For j=0 curve
y^2 = x^3 + b over F_p we compute the six sextic-twist orders via the CM
representation 4p = A^2 + 27 B^2 (A = 1 mod 3), then test all six orders for
primality, and scan c upward for the first c with a prime twist order.
"""

import json
import math
import sys
from collections import Counter

# Deterministic Miller-Rabin bases for n < 3.317e24 (~2^81.5):
# first 13 prime bases suffice; use 20 for extra margin (all our n < 2^81).
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def isqrt_exact(n):
    if n < 0:
        return None
    r = math.isqrt(n)
    if r * r == n:
        return r
    return None


def tonelli_shanks(n, p):
    """Square root of n modulo odd prime p, assuming it is a quadratic residue."""
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    # factor p-1 = q * 2^s
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    # find quadratic non-residue
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i >= m:
                raise ValueError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def cornacchia_3(p):
    """Find x,y > 0 with p = x^2 + 3 y^2 for prime p = 1 mod 3."""
    t = tonelli_shanks((-3) % p, p)
    if t * t % p != (-3) % p:
        raise ValueError("sqrt(-3) check failed")
    if t > p // 2:
        t = p - t
    r0, r1 = p, t
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    y = isqrt_exact((p - x * x) // 3) if (p - x * x) % 3 == 0 else None
    if y is None:
        raise ValueError("Cornacchia failed")
    if x * x + 3 * y * y != p:
        raise ValueError("Cornacchia norm failed")
    return x, y


def cm_AB(p):
    """Return A,B with 4p = A^2 + 27 B^2 and A = 1 mod 3."""
    x, y = cornacchia_3(p)
    candidates = [
        (2 * x, 2 * y),
        (x - 3 * y, x + y),
        (-x - 3 * y, x - y),
    ]
    for A, C in candidates:
        if C % 3 == 0:
            B = C // 3
            if A * A + 27 * B * B == 4 * p:
                if A % 3 != 1:
                    A = -A
                if A % 3 == 1 and A * A + 27 * B * B == 4 * p:
                    return A, B
    raise ValueError("CM representation failed for p=%d" % p)


def twist_orders(p):
    """The six sextic-twist orders of j=0 curves y^2=x^3+b over F_p, p=1 mod 6."""
    A, B = cm_AB(p)
    traces = [
        A,
        -A,
        (A + 9 * B) // 2,
        -(A + 9 * B) // 2,
        (A - 9 * B) // 2,
        -(A - 9 * B) // 2,
    ]
    orders = [p + 1 - t for t in traces]
    for t in traces:
        if (p + 1 - t) <= 0:
            raise ValueError("nonpositive order")
    if sum(orders) != 6 * (p + 1):
        raise ValueError("trace sum check failed")
    return orders


def brute_twist_orders(p):
    """Brute-force point counts for y^2=x^3+b over F_p, all b, deduplicated."""
    if p % 6 != 1:
        return None
    quad = set((x * x) % p for x in range(p))
    orders = set()
    for b in range(1, p):
        cnt = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                cnt += 1
            elif rhs in quad:
                cnt += 2
        orders.add(cnt)
    return sorted(orders)


def validate_formula():
    """Validate twist-order formula against brute force for all p=1 mod 6 up to 200."""
    checked = 0
    for p in range(7, 200):
        if p % 6 != 1 or not is_prime(p):
            continue
        pred = sorted(twist_orders(p))
        obs = brute_twist_orders(p)
        if pred != obs:
            raise AssertionError("formula mismatch p=%d pred=%s obs=%s" % (p, pred, obs))
        checked += 1
    return checked


def compute_for_k(k):
    n = 1 << k
    c = 3
    while True:
        p = n - c
        if p > 0 and is_prime(p):
            break
        c += 6
    literal_c = c
    literal_p = n - c
    literal_orders = twist_orders(literal_p)
    literal_primes = [o for o in literal_orders if is_prime(o)]
    # scan upward from literal c for first c with a prime twist order
    scan_c = literal_c
    first_c = None
    first_orders = None
    first_primes = None
    tested_prime_p = 0
    while True:
        p = n - scan_c
        if p > 0 and is_prime(p):
            tested_prime_p += 1
            orders = twist_orders(p)
            primes = [o for o in orders if is_prime(o)]
            if primes:
                first_c = scan_c
                first_orders = orders
                first_primes = primes
                break
        scan_c += 6
        if scan_c - literal_c > 100000:
            raise RuntimeError("scan bound exceeded")
    gap = first_c - literal_c
    return {
        "k": k,
        "literal_c": literal_c,
        "literal_p": str(literal_p),
        "literal_p_bits": literal_p.bit_length(),
        "literal_orders": [str(o) for o in literal_orders],
        "literal_orders_prime_flags": [bool(is_prime(o)) for o in literal_orders],
        "literal_has_prime_twist": bool(literal_primes),
        "literal_obstruction": len(literal_primes) == 0,
        "first_prime_twist_c": first_c,
        "gap": gap,
        "first_prime_twist_orders": [str(o) for o in first_orders],
        "first_prime_twist_primes": [str(o) for o in first_primes],
        "prime_p_values_tested_in_scan": tested_prime_p,
    }


def main():
    validated = validate_formula()
    rows = [compute_for_k(k) for k in range(52, 81, 2)]
    all_obstructed = all(r["literal_obstruction"] for r in rows)
    any_prime_literal = any(r["literal_has_prime_twist"] for r in rows)
    max_gap = max(r["gap"] for r in rows)
    refuted_gap = any(r["gap"] >= 500 for r in rows)
    if any_prime_literal:
        refuted = True
        note = "literal c has a prime twist for at least one k; hypothesis refuted"
    elif refuted_gap:
        refuted = True
        note = "at least one gap >= 500; 500-proximity conjunct refuted"
    else:
        refuted = False
        note = "all literal c obstructed and all gaps < 500; hypothesis supported"
    result = {
        "ok": True,
        "validated_small_primes": validated,
        "ks": [r["k"] for r in rows],
        "all_literal_obstructed": all_obstructed,
        "all_gaps_below_500": not refuted_gap,
        "max_gap": max_gap,
        "hypothesis_refuted": refuted,
        "summary": note,
        "rows": rows,
    }
    print(json.dumps(result, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
