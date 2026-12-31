#!/usr/bin/env python3
"""T-10671: Prime-twist delay gap census for even k in [82,112].

For each even k in [82,112], let c_lit be the least c == 3 (mod 6) such that
p = 2^k - c is prime.  Write p = x^2 + 3 y^2 by Cornacchia and convert to
4p = A^2 + 27 B^2 with A == 1 (mod 3).  The six j=0 sextic-twist orders are
N = p + 1 - t for t in {A, -A, (A+9B)/2, -(A+9B)/2, (-A+9B)/2, -(-A+9B)/2}.
Scan c = c_lit, c_lit+6, ... while p is prime until some N is prime; report
the gap first_prime_twist_c - c_lit.  Every composite literal-minimum order is
certified by an explicit nontrivial factor.  Also cross-checks k=52,56,60
against the verified pairs 183/669, 27/93, 93/399.

Deterministic; requires sympy for isprime only.
"""
import json
import math
from sympy import isprime

K_LIST = list(range(82, 113, 2))
CROSS_CHECK = {52: (183, 669), 56: (27, 93), 60: (93, 399)}


def sqrt_minus3(p):
    """Return t with t^2 == -3 (mod p) for prime p == 1 (mod 3)."""
    e = (p - 1) // 3
    g = 2
    while True:
        w = pow(g, e, p)
        if w != 1:
            break
        g += 1
    t = (2 * w + 1) % p
    if t > p // 2:
        t = p - t
    return t


def cornacchia_3(p):
    """Solve p = x^2 + 3 y^2 for prime p == 1 (mod 3)."""
    t = sqrt_minus3(p)
    r0, r1 = p, t
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    rem = p - x * x
    if rem % 3 != 0:
        raise AssertionError("Cornacchia remainder not divisible by 3")
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        raise AssertionError("Cornacchia remainder is not a square")
    assert x * x + 3 * y * y == p
    return x, y


def AB_from_xy(x, y, p):
    """Convert p = x^2 + 3 y^2 to 4p = A^2 + 27 B^2 with A == 1 (mod 3)."""
    U, V = 2 * x, 2 * y
    assert U * U + 3 * V * V == 4 * p
    candidates = [
        (U, V),
        ((-U - 3 * V) // 2, (U - V) // 2),
        ((U + 3 * V) // 2, (-U + V) // 2),
        ((-U + 3 * V) // 2, (-U - V) // 2),
        ((U - 3 * V) // 2, (U + V) // 2),
        (-U, -V),
    ]
    for A, W in candidates:
        if W % 3 == 0:
            B = W // 3
            if A % 3 != 1:
                A, B = -A, -B
            assert A % 3 == 1
            assert A * A + 27 * B * B == 4 * p
            return A, B
    raise AssertionError("no Eisenstein unit made the imaginary part divisible by 3")


def twist_traces(A, B):
    assert (A + 9 * B) % 2 == 0
    base = [A, (A + 9 * B) // 2, (-A + 9 * B) // 2]
    return base + [-t for t in base]


def twist_orders(p, A, B):
    return [p + 1 - t for t in twist_traces(A, B)]


def validate_orders(p, A, B):
    orders = twist_orders(p, A, B)
    assert sum(orders) == 6 * (p + 1)
    traces = [p + 1 - n for n in orders]
    assert sum(t * t for t in traces) == 12 * p
    assert all(n > 0 for n in orders)
    return orders


# --- Explicit nontrivial factor certification (small trial division + Pollard rho) ---
def small_primes(limit=2000):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


SMALL_PRIMES = small_primes()


def brent_factor(n, seed=1):
    """Find a nontrivial factor of composite n; deterministic seed."""
    if n % 2 == 0:
        return 2
    for c in range(seed, seed + 30):
        y = (2 + c) % n
        r = 1
        q = 1
        g = 1
        m = 64
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    raise AssertionError("failed to find factor")


def nontrivial_factor(n):
    for q in SMALL_PRIMES:
        if n % q == 0 and q < n:
            return q
    d = brent_factor(n)
    assert 1 < d < n and n % d == 0
    return d


# --- Direct point-count sanity check of the sextic twist order formula ---
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def direct_curve_order(p, b):
    # E_b: y^2 = x^3 + b over F_p (p odd); count including infinity.
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def primitive_root(p):
    phi = p - 1
    factors = []
    m = phi
    q = 2
    while q * q <= m:
        if m % q == 0:
            factors.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        factors.append(m)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise AssertionError("no primitive root")


def small_formula_check():
    checked = []
    for p in [7, 13, 19, 31, 37, 43]:
        assert p % 6 == 1
        x, y = cornacchia_3(p)
        A, B = AB_from_xy(x, y, p)
        predicted = sorted(validate_orders(p, A, B))
        g = primitive_root(p)
        observed = sorted(direct_curve_order(p, pow(g, j, p)) for j in range(6))
        assert predicted == observed, (p, predicted, observed)
        checked.append({"p": p, "A": A, "B": B, "orders": predicted})
    return checked


def census_one(k):
    c = 3
    c_lit = None
    p_lit = None
    A_lit = B_lit = None
    orders_lit = None
    first = None
    while first is None:
        p = (1 << k) - c
        if isprime(p):
            x, y = cornacchia_3(p)
            A, B = AB_from_xy(x, y, p)
            orders = validate_orders(p, A, B)
            prime_flags = [bool(isprime(n)) for n in orders]
            if c_lit is None:
                c_lit = c
                p_lit, A_lit, B_lit = p, A, B
                orders_lit = orders
            if any(prime_flags):
                first = {
                    "c": c, "p": p, "A": A, "B": B,
                    "orders": orders, "prime_flags": prime_flags,
                    "prime_orders": [n for n, f in zip(orders, prime_flags) if f],
                }
        c += 6

    literal_records = []
    literal_has_prime = False
    for n in orders_lit:
        is_p = bool(isprime(n))
        literal_has_prime = literal_has_prime or is_p
        rec = {"order": str(n), "is_prime": is_p}
        if not is_p:
            d = nontrivial_factor(n)
            assert 1 < d < n and n % d == 0
            rec["nontrivial_factor"] = str(d)
        else:
            rec["nontrivial_factor"] = None
        literal_records.append(rec)

    first_records = []
    for n, f in zip(first["orders"], first["prime_flags"]):
        first_records.append({"order": str(n), "is_prime": f})

    return {
        "k": k,
        "c_lit": c_lit,
        "p_lit": str(p_lit),
        "A_lit": str(A_lit),
        "B_lit": str(B_lit),
        "literal_orders": literal_records,
        "literal_has_prime_order": literal_has_prime,
        "first_prime_twist_c": first["c"],
        "gap": first["c"] - c_lit,
        "first_p": str(first["p"]),
        "first_A": str(first["A"]),
        "first_B": str(first["B"]),
        "first_prime_twist_orders": first_records,
        "first_prime_orders": [str(n) for n in first["prime_orders"]],
    }


def main():
    formula_checks = small_formula_check()

    cross = {}
    for k, (exp_lit, exp_first) in CROSS_CHECK.items():
        rec = census_one(k)
        assert rec["c_lit"] == exp_lit
        assert rec["first_prime_twist_c"] == exp_first
        cross[str(k)] = {
            "c_lit": rec["c_lit"], "first_prime_twist_c": rec["first_prime_twist_c"],
            "expected": [exp_lit, exp_first], "matches": True,
        }

    rows = [census_one(k) for k in K_LIST]
    assert all(not r["literal_has_prime_order"] or r["gap"] == 0 for r in rows)
    max_gap = max(r["gap"] for r in rows)
    max_k = [r["k"] for r in rows if r["gap"] == max_gap]
    gaps_ge_10000 = [r["k"] for r in rows if r["gap"] >= 10000]
    hypothesis_refuted = len(gaps_ge_10000) == 0

    out = {
        "ok": True,
        "task": "T-10671",
        "k_range": [82, 112],
        "hypothesis": "There exists an even k in [82,112] whose first prime-twist c is at least c_lit + 10000.",
        "hypothesis_refuted": hypothesis_refuted,
        "gaps_at_least_10000": gaps_ge_10000,
        "max_gap": max_gap,
        "max_gap_k": max_k,
        "cross_check": cross,
        "small_prime_formula_check": formula_checks,
        "census": rows,
    }
    assert out["ok"] is True
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
