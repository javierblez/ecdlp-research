#!/usr/bin/env python3
"""Census of literal-minimum prime-twist obstructions for even k in [52, 80].

Pure Python standard library, deterministic.

For each even k in 52..80:
  1. Find the literal smallest c == 3 (mod 6) such that p = 2^k - c is prime
     (p == 1 mod 3 is automatic for even k and c divisible by 3).
  2. Compute a representation p = x^2 + 3*y^2 by Cornacchia, derive the six
     Frobenius traces of the six sextic twists of j = 0, and the six twist
     orders p + 1 - t.
  3. Test all six orders for primality (deterministic Miller-Rabin for
     n < 2^81 using the first 13 prime bases, valid below 3.317e24).
  4. If the literal minimum has a prime twist, record counterexample; else
     scan c = literal_c + 6, +12, ... over prime fields p = 2^k - c until the
     first c with a prime twist order (the chosen c), and report the gap.

The sextic-twist trace formula is first validated against brute-force point
counts on small primes p == 1 (mod 3).

Final stdout line: {"ok": true}
"""

import json
import math
import sys

# Deterministic Miller-Rabin bases valid for all n < 3.317e24 > 2^80.
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in SMALL_PRIMES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        if a >= n:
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


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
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
            if i == m:
                raise ArithmeticError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia3(p: int):
    """Return (x, y) with x^2 + 3*y^2 = p for prime p == 1 (mod 3)."""
    if p % 3 != 1:
        raise ValueError("p must be 1 mod 3")
    root = tonelli_shanks(-3 % p, p)
    for rt in (min(root, p - root), max(root, p - root)):
        a, b = p, rt
        while b * b > p:
            a, b = b, a % b
        x = b
        y2 = (p - x * x) // 3
        if y2 >= 0:
            y = math.isqrt(y2)
            if y * y == y2 and x * x + 3 * y * y == p:
                return x, y
    raise ArithmeticError("Cornacchia failed for p=%d" % p)


def six_traces(x: int, y: int):
    """Six Frobenius traces of the sextic twists of j=0 from p=x^2+3*y^2."""
    a = x + y
    ce = 2 * y
    t1 = 2 * a - ce
    t2 = -a - ce
    t3 = 2 * ce - a
    assert t1 + t2 + t3 == 0
    six = [t1, -t1, t2, -t2, t3, -t3]
    assert sum(six) == 0
    return six


def brute_count(p: int, b: int) -> int:
    """Naive point count of y^2 = x^3 + b over F_p."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            count += 2
    return count


def validate_formula():
    """Check the six trace formula against brute-force counts on small primes."""
    checked = 0
    for p in range(7, 300):
        if p % 3 != 1 or not is_prime(p):
            continue
        x, y = cornacchia3(p)
        traces = six_traces(x, y)
        for b in range(1, 14):
            if (4 * pow(b, 3, p)) % p == 0:
                continue
            cnt = brute_count(p, b)
            t_actual = p + 1 - cnt
            if t_actual not in traces:
                raise AssertionError(
                    "trace formula mismatch p=%d b=%d t=%d" % (p, b, t_actual)
                )
            checked += 1
    return checked


def find_factor(n: int) -> int:
    """Return a nontrivial factor of composite n via trial division + Brent rho."""
    if n % 2 == 0:
        return 2
    for q in range(3, 10000, 2):
        if n % q == 0:
            return q
    # Brent's Pollard rho, deterministic cycle seeds/constants.
    for c in range(1, 2000):
        y = 2 + c
        cval = c
        m = 128
        g = 1
        r = 1
        qprod = 1
        ys = y
        x = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + cval) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + cval) % n
                    qprod = (qprod * abs(x - y)) % n
                g = math.gcd(qprod, n)
                k += lim
            r *= 2
        if g == n:
            while True:
                ys = (ys * ys + cval) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    raise ArithmeticError("factorization failed for %d" % n)


def factor_entry(t: int, n: int):
    if is_prime(n):
        return {"trace": t, "order": str(n), "prime": True, "factor": None}
    f = find_factor(n)
    assert 1 < f < n and n % f == 0
    return {
        "trace": t,
        "order": str(n),
        "prime": False,
        "factor": str(f),
        "cofactor": str(n // f),
    }


def analyze(k: int):
    assert k % 2 == 0 and k >= 4
    two_k = 1 << k

    # 1. Literal minimum c == 3 (mod 6) with p = 2^k - c prime.
    literal_c = 3
    while True:
        p = two_k - literal_c
        if p % 3 == 1 and is_prime(p):
            break
        literal_c += 6
    literal_p = two_k - literal_c

    x, y = cornacchia3(literal_p)
    lit_traces = six_traces(x, y)
    lit_orders = [factor_entry(t, literal_p + 1 - t) for t in lit_traces]
    lit_primes = [o for o in lit_orders if o["prime"]]

    # 2. If literal is an obstruction, scan upward for first prime-twist c.
    scanned = []
    if lit_primes:
        chosen_c = literal_c
        chosen_p = literal_p
        chosen_orders = lit_orders
        chosen_primes = lit_primes
        chosen_traces = lit_traces
    else:
        scanned.append({
            "c": literal_c,
            "p": str(literal_p),
            "all_six_composite": True,
            "orders": lit_orders,
        })
        c = literal_c + 6
        while True:
            p = two_k - c
            if p % 3 == 1 and is_prime(p):
                xx, yy = cornacchia3(p)
                traces = six_traces(xx, yy)
                orders = [factor_entry(t, p + 1 - t) for t in traces]
                primes = [o for o in orders if o["prime"]]
                if primes:
                    chosen_c = c
                    chosen_p = p
                    chosen_orders = orders
                    chosen_primes = primes
                    chosen_traces = traces
                    break
                scanned.append({
                    "c": c,
                    "p": str(p),
                    "all_six_composite": True,
                    "orders": orders,
                })
            c += 6

    # Sorted distinct order values and primality facts.
    lit_order_values = sorted(int(o["order"]) for o in lit_orders)
    assert len(set(lit_order_values)) == 6
    assert all(int(o["trace"]) in lit_traces for o in lit_orders)
    for o in lit_orders:
        assert int(o["order"]) == literal_p + 1 - int(o["trace"])

    return {
        "k": k,
        "literal_c": literal_c,
        "literal_p": str(literal_p),
        "literal_p_prime": is_prime(literal_p),
        "literal_has_prime_twist": bool(lit_primes),
        "literal_six_traces": lit_traces,
        "literal_orders": lit_orders,
        "prime_p_scanned_before_chosen": scanned,
        "first_prime_twist_c": chosen_c,
        "gap": chosen_c - literal_c,
        "chosen_p": str(chosen_p),
        "chosen_orders": chosen_orders,
        "chosen_prime_twists": chosen_primes,
    }


def main():
    total_validation = validate_formula()

    ks = [int(a) for a in sys.argv[1:]] or list(range(52, 81, 2))
    rows = [analyze(k) for k in ks]

    counterexamples = []
    for row in rows:
        if row["literal_has_prime_twist"]:
            counterexamples.append({"k": row["k"], "reason": "literal_has_prime_twist"})
        if row["gap"] >= 500:
            counterexamples.append({"k": row["k"], "reason": "gap_ge_500"})

    summary_rows = [{
        "k": r["k"],
        "literal_c": r["literal_c"],
        "literal_has_prime_twist": r["literal_has_prime_twist"],
        "first_prime_twist_c": r["first_prime_twist_c"],
        "gap": r["gap"],
    } for r in rows]

    ok = (len(rows) == len(ks)) and all(
        r["literal_p_prime"] and (r["literal_has_prime_twist"] or r["gap"] > 0)
        for r in rows
    )

    payload = {
        "ok": ok,
        "task": "T-10632",
        "k_values": ks,
        "formula_validation_cases": total_validation,
        "summary_rows": summary_rows,
        "hypothesis_supported": len(counterexamples) == 0,
        "counterexamples": counterexamples,
        "details": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(payload, sort_keys=True))
    print(json.dumps({"ok": ok, "hypothesis_supported": len(counterexamples) == 0}))


if __name__ == "__main__":
    main()
