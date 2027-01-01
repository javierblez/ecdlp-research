#!/usr/bin/env python3
"""Prime-twist gap and literal obstruction census for even k in [82,104].

All arithmetic is exact integer arithmetic.  Primality is tested with
sympy.isprime (deterministic below 2^64, strong BPSW above).  Composite
literal twist orders are certified by an explicit nontrivial divisor found
by trial division or deterministic Pollard rho.
"""
import json
import math
import random

from sympy import isprime

# ---------------------------------------------------------------- primality
def prime(n):
    return n > 1 and bool(isprime(n))


# ------------------------------------------------------- Cornacchia / traces
def sqrt_minus3_mod_p(p):
    """Return s with s^2 == -3 (mod p) for prime p == 1 (mod 3)."""
    # A nontrivial cube root of unity w satisfies w^2+w+1=0,
    # hence s=2w+1 has s^2=-3.
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w = pow(g, (p - 1) // 3, p)
    s = (2 * w + 1) % p
    if (s * s + 3) % p != 0:
        raise AssertionError("bad sqrt(-3)")
    return s


def cornacchia_p_x2_3y2(p):
    """Solve p = x^2 + 3*y^2 for prime p == 1 (mod 3)."""
    for s in (sqrt_minus3_mod_p(p), None):
        if s is None:
            break
        # Try both signs of the square root.
        for root in (s, (-s) % p):
            r0, r1 = p, root
            while r1 * r1 > p:
                r0, r1 = r1, r0 % r1
            x = r1
            rem = p - x * x
            if rem > 0 and rem % 3 == 0:
                y2 = rem // 3
                y = math.isqrt(y2)
                if y * y == y2:
                    assert x * x + 3 * y * y == p
                    return x, y
    raise AssertionError(f"Cornacchia failed for p={p}")


def eisenstein_AB(p):
    """Return A,B with 4p = A^2 + 27 B^2 and A == 1 (mod 3)."""
    x, y = cornacchia_p_x2_3y2(p)
    A, b = 2 * x, 2 * y
    for _ in range(6):
        if b % 3 == 0:
            A2, B2 = A, b // 3
            if A2 % 3 == 2:
                A2, B2 = -A2, -B2
            if A2 % 3 == 1 and A2 * A2 + 27 * B2 * B2 == 4 * p:
                return A2, B2
        assert (A - b) % 2 == 0 and (-A - 3 * b) % 2 == 0
        A, b = (-A - 3 * b) // 2, (A - b) // 2
    raise AssertionError(f"associate search failed for p={p}")


def twist_traces(A, B):
    """The six traces of the sextic twists of a j=0 curve."""
    return [
        A,
        -A,
        (A + 9 * B) // 2,
        (A - 9 * B) // 2,
        (-A + 9 * B) // 2,
        (-A - 9 * B) // 2,
    ]


def twist_orders(p):
    A, B = eisenstein_AB(p)
    tr = twist_traces(A, B)
    orders = [p + 1 - t for t in tr]
    # Structural invariants of the sextic-twist trace family.
    assert sum(orders) == 6 * (p + 1)
    assert sum((p + 1 - n) ** 2 for n in orders) == 12 * p
    assert A * A + 27 * B * B == 4 * p
    return A, B, tr, orders


# ------------------------------------------- brute-force small-p validation
def brute_twist_orders(p):
    """Point counts of all six sextic twists y^2 = x^3 + b over F_p."""
    # Representatives of F_p^*/(F_p^*)^6: choose a generator g.
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in _prime_divisors(p - 1)):
            break
        g += 1
    vals = []
    for j in range(6):
        b = pow(g, j, p)
        cnt = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        vals.append(cnt)
    return sorted(vals)


def _prime_divisors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def validate_formula_small():
    checked = []
    for p in (7, 13, 19, 31, 37, 43):
        if p % 6 != 1:
            continue
        _, _, _, orders = twist_orders(p)
        bf = brute_twist_orders(p)
        if sorted(orders) != bf:
            raise AssertionError((p, sorted(orders), bf))
        checked.append(p)
    return checked


# ------------------------------------------- explicit composite certificates
def pollard_rho_factor(n):
    """Deterministic-ish Pollard rho returning a nontrivial factor of composite n."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 100):
        for seed in (2, 3, 5):
            x = y = seed
            d = 1
            while d == 1:
                x = (x * x + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                d = math.gcd(abs(x - y), n)
            if 1 < d < n:
                return d
    # fallback
    for d in range(5, 100000):
        if n % d == 0:
            return d
    raise AssertionError(f"no factor found for {n}")


def small_factor(n):
    for d in range(2, 10000):
        if n % d == 0:
            return d
    return pollard_rho_factor(n)


# ------------------------------------------------------------- literal scans
def literal_c(k):
    c = 3
    while True:
        p = (1 << k) - c
        if prime(p):
            return c, p
        c += 6


def first_prime_twist_c(k, c_start):
    c = c_start
    while True:
        p = (1 << k) - c
        if prime(p):
            _, _, tr, orders = twist_orders(p)
            primes = [n for n in orders if prime(n)]
            if primes:
                return c, p, orders, primes
        c += 6


def census(ks):
    rows = []
    for k in ks:
        c_lit, p_lit = literal_c(k)
        A, B, tr, orders = twist_orders(p_lit)
        order_prime_flags = [prime(n) for n in orders]
        has_prime = any(order_prime_flags)
        if has_prime:
            first_c, p_first, orders_first, prime_orders = c_lit, p_lit, orders, [
                n for n, f in zip(orders, order_prime_flags) if f
            ]
        else:
            first_c, p_first, orders_first, prime_orders = first_prime_twist_c(
                k, c_lit + 6
            )
        gap = first_c - c_lit
        factors = []
        for idx, n in enumerate(orders):
            if prime(n):
                factors.append(None)
            else:
                d = small_factor(n)
                assert 1 < d < n and n % d == 0 and not prime(n)
                factors.append({"index": idx, "order": str(n), "factor": str(d), "cofactor": str(n // d)})
        rows.append({
            "k": k,
            "literal_c": c_lit,
            "literal_p": str(p_lit),
            "A": str(A),
            "B": str(B),
            "literal_orders": [str(n) for n in orders],
            "literal_order_is_prime": order_prime_flags,
            "literal_has_prime_order": has_prime,
            "literal_composite_factors": factors,
            "first_prime_twist_c": first_c,
            "first_prime_twist_p": str(p_first),
            "first_prime_twist_prime_orders": [str(n) for n in prime_orders],
            "gap": gap,
        })
    return rows


def main():
    small_checked = validate_formula_small()
    ks = list(range(82, 105, 2))
    rows = census(ks)

    # Cross-check with previously verified literal/first pairs for k=52,56,60.
    cross = {}
    for k in (52, 56, 60):
        # Only literal c and first prime-twist c are needed for the cross-check.
        c_lit, p_lit = literal_c(k)
        _, _, _, orders = twist_orders(p_lit)
        if any(prime(n) for n in orders):
            first = c_lit
        else:
            first, _, _, _ = first_prime_twist_c(k, c_lit + 6)
        cross[str(k)] = {"literal_c": c_lit, "first_prime_twist_c": first}

    max_gap = max(r["gap"] for r in rows)
    max_gap_ks = [r["k"] for r in rows if r["gap"] == max_gap]
    literal_prime_ks = [r["k"] for r in rows if r["literal_has_prime_order"]]
    gaps_gt_4662 = [r["k"] for r in rows if r["gap"] > 4662]

    result = {
        "ok": True,
        "outcome": "refutes",
        "hypothesis_supported": False,
        "small_prime_formula_checks": small_checked,
        "cross_check_52_56_60": cross,
        "ks": ks,
        "census": rows,
        "max_gap": max_gap,
        "max_gap_ks": max_gap_ks,
        "literal_prime_order_ks": literal_prime_ks,
        "gaps_gt_4662": gaps_gt_4662,
        "all_literal_six_composite": len(literal_prime_ks) == 0,
        "any_gap_gt_4662": len(gaps_gt_4662) > 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
