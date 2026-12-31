#!/usr/bin/env python3
"""Independent verifier for the T-10512 k=44, k=48 pseudo-Mersenne census.

This file is intentionally written separately from census.py.  It re-implements
the CM/trace, primality, factorization, elliptic-curve, and minimal-b checks
from the task statement and then recomputes the whole census.  It does not
import or execute census.py.

Final stdout line: {"ok": true}
"""

import json
import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 90

MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
PI_DEC = Decimal(
    "3.14159265358979323846264338327950288419716939937510"
    "58209749445923078164062862089986280348253421170679"
)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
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


def is_prime_trial(n):
    if n < 2:
        return False
    lim = math.isqrt(n)
    sieve = bytearray(b"\x01") * (lim + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(lim) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:lim + 1:i] = b"\x00" * (((lim - start) // i) + 1)
    for q in range(2, lim + 1):
        if sieve[q] and n % q == 0:
            return n == q
    return True


def find_factor(n):
    if n % 2 == 0:
        return 2
    q = 3
    while q * q <= n and q <= 500000:
        if n % q == 0:
            return q
        q += 2
    for c in range(1, 1000):
        x = 2
        y = 2
        d = 1
        it = 0
        while d == 1 and it < 300000:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            it += 1
        if 1 < d < n:
            return d
    raise ArithmeticError("no factor for %d" % n)


def tonelli(n, p):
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
                raise ArithmeticError("tonelli")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia3(p):
    root = tonelli(-3 % p, p)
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
    raise ArithmeticError("cornacchia")


def six_traces(x, y):
    a = x + y
    ce = 2 * y
    t1 = 2 * a - ce
    t2 = -a - ce
    t3 = 2 * ce - a
    assert t1 + t2 + t3 == 0
    return [t1, -t1, t2, -t2, t3, -t3], (t1, t2, t3)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        k >>= 1
        if k:
            Q = ec_add(Q, Q, p)
    return R


def find_point(b, p, skip_x=None):
    x = 0
    while True:
        if x != skip_x:
            rhs = (x * x % p * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                return (x, tonelli(rhs, p))
        x += 1


def minimal_b(p, r):
    b = 1
    while True:
        P = find_point(b, p)
        if ec_mul(r, P, p) is None:
            assert 2 * r > p + 1 + 2 * (math.isqrt(p) + 1)
            return b, P
        b += 1


def order_info(t, p):
    n = p + 1 - t
    if is_prime(n):
        return {"trace": t, "order": n, "prime": True, "factor": None}
    f = find_factor(n)
    assert 1 < f < n and n % f == 0
    return {"trace": t, "order": n, "prime": False,
            "factor": f, "cofactor": n // f}


def check_certificates(k, p, r, b, P, P2, t_curve,
                      chosen_orders, intermediate_cs, chosen_c):
    """Verify one selected curve and the full order table around it."""
    assert is_prime_trial(p)
    assert is_prime_trial(r)
    assert r == p + 1 - t_curve

    # Minimal b for the exact order r: every smaller b must fail [r]P = O.
    for bb in range(1, b):
        Pb = find_point(bb, p)
        assert ec_mul(r, Pb, p) is not None, (k, bb, "not minimal")
    assert ec_mul(r, P, p) is None
    assert ec_mul(r, P2, p) is None
    assert P != P2
    for Q in (P, P2):
        x, y = Q
        assert (y * y - (x * x % p * x + b)) % p == 0
        assert y != 0

    # CM identity for the curve trace and for every signed trace.
    x, y = cornacchia3(p)
    six, orbit = six_traces(x, y)
    # Recompute the six orders and compare the complete table.
    recomputed = [order_info(t, p) for t in six]
    assert recomputed == chosen_orders
    for o in recomputed:
        num = 4 * p - o["trace"] * o["trace"]
        assert num > 0 and num % 3 == 0
        cf2 = num // 3
        cf = math.isqrt(cf2)
        assert cf * cf == cf2
    cf_curve = math.isqrt((4 * p - t_curve * t_curve) // 3)
    assert 4 * p == t_curve * t_curve + 3 * cf_curve * cf_curve
    assert sum(orbit) == 0
    assert sum(six) == 0

    # Extension orders N_n = p^n + 1 - V_n and exact cofactors.
    V = [2, t_curve]
    for n in range(2, 6):
        V.append(t_curve * V[-1] - p * V[-2])
    for n in range(2, 6):
        N_n = p ** n + 1 - V[n]
        assert N_n % r == 0
        C_n = N_n // r
        assert C_n * r == N_n
        ghs = Decimal(p) ** (Decimal(2) - Decimal(2) / n)
        rho = (PI_DEC * Decimal(r) / Decimal(12)).sqrt()
        assert ghs > rho

    # Literal minimum and all prime-p c before the selected one: no prime
    # twist except at the selected c, with explicit factors for composites.
    for cc in intermediate_cs:
        assert cc < chosen_c
        pc = (1 << k) - cc
        assert is_prime_trial(pc)
        xc, yc = cornacchia3(pc)
        sixc, orbitc = six_traces(xc, yc)
        ordersc = [order_info(t, pc) for t in sixc]
        assert all(not o["prime"] for o in ordersc), (k, cc)
        for o in ordersc:
            assert 1 < o["factor"] < o["order"]
            assert o["order"] == o["factor"] * o["cofactor"]

    # The chosen c has exactly one prime order, and its order table matches.
    pc = (1 << k) - chosen_c
    assert is_prime_trial(pc)
    xc, yc = cornacchia3(pc)
    sixc, orbitc = six_traces(xc, yc)
    ordersc = [order_info(t, pc) for t in sixc]
    assert sum(1 for o in ordersc if o["prime"]) == 1
    assert [o for o in ordersc if o["prime"]][0]["order"] == r
    assert [o for o in ordersc if o["prime"]][0]["trace"] == t_curve
    for o in ordersc:
        if not o["prime"]:
            assert 1 < o["factor"] < o["order"]
            assert o["order"] == o["factor"] * o["cofactor"]


# Expected census values (independently recomputed by the verifier itself;
# these constants are used only to cross-check the recomputation).
EXPECTED = {
    44: {
        "literal_c": 117,
        "literal_p": 17592186044299,
        "chosen_c": 117,
        "p": 17592186044299,
        "r": 17592178522273,
        "b": 3,
        "P": (1, 17592186044297),
        "P2": (3, 17529640486013),
        "t": 7522027,
        "intermediate_cs": [],
    },
    48: {
        "literal_c": 93,
        "literal_p": 281474976710563,
        "chosen_c": 513,
        "p": 281474976710143,
        "r": 281474965731367,
        "b": 5,
        "P": (3, 208469848170238),
        "P2": (4, 22494968523786),
        "t": 10978777,
        "intermediate_cs": [93, 147, 165, 189, 243, 369, 459],
    },
}


def analyze(k):
    e = EXPECTED[k]
    # Literal minimum c with p prime and p == 1 (mod 3).
    c = 3
    while True:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p):
            break
        c += 6
    assert c == e["literal_c"] and p == e["literal_p"]
    assert is_prime_trial(p)

    # Recompute the literal six-order table and its factors.
    x, y = cornacchia3(p)
    six, orbit = six_traces(x, y)
    literal_orders = [order_info(t, p) for t in six]
    assert sum(1 for o in literal_orders if o["prime"]) == (
        1 if k == 44 else 0)

    # Walk c = 3 (mod 6) to the first c with a prime twist, recording every
    # prime-p c before it.  For k=44 the literal c already has a prime twist.
    intermediate = []
    if not any(o["prime"] for o in literal_orders):
        intermediate.append(c)
        c += 6
        while True:
            p = (1 << k) - c
            if p % 3 == 1 and is_prime(p):
                orders = [order_info(t, p) for t in six_traces(*cornacchia3(p))[0]]
                if any(o["prime"] for o in orders):
                    break
                intermediate.append(c)
            c += 6
    chosen_c = c
    assert chosen_c == e["chosen_c"]
    p = (1 << k) - chosen_c
    assert p == e["p"]
    assert is_prime_trial(p)
    x, y = cornacchia3(p)
    six, orbit = six_traces(x, y)
    chosen_orders = [order_info(t, p) for t in six]
    primes = [o for o in chosen_orders if o["prime"]]
    assert len(primes) == 1
    t_curve = primes[0]["trace"]
    r = primes[0]["order"]
    assert r == e["r"]
    assert t_curve == e["t"]

    # Minimal b and the two explicit witnesses.
    b, P = minimal_b(p, r)
    assert b == e["b"]
    P2 = find_point(b, p, skip_x=P[0])
    assert P2 != P
    assert P == e["P"] and P2 == e["P2"]

    check_certificates(
        k, p, r, b, P, P2, t_curve, chosen_orders,
        intermediate, chosen_c)
    assert intermediate == e["intermediate_cs"]

    return {
        "k": k,
        "literal_min_c": e["literal_c"],
        "literal_min_p": e["literal_p"],
        "literal_has_prime_twist": any(o["prime"] for o in literal_orders),
        "chosen_c": chosen_c,
        "chosen_p": p,
        "prime_order_r": r,
        "minimal_b": b,
        "P": P,
        "P2": P2,
        "trace": t_curve,
        "intermediate_prime_p_cs": intermediate,
        "ok": True,
    }


def main():
    rows = [analyze(k) for k in (44, 48)]
    print(json.dumps({"verifier": "independent", "curves": rows}, indent=1,
                     default=str))
    print(json.dumps({"ok": all(row["ok"] for row in rows)}))


if __name__ == "__main__":
    main()