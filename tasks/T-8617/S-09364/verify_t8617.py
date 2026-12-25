#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8617 (ECDLP.R408J0.H2):
6-unit sextic-twist trace moments (sum t_i = 0, sum t_i^2 = 12*p, sum t_i^4 = 36*p^2)
and group-order sum 6*(p + 1) across the first 20 primes p == 1 (mod 6) above 1000.
"""

import json
import math
import sys
import time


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


def tonelli_shanks(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    assert (r * r) % p == a
    return r


def find_primitive_root(p: int) -> int:
    """Return smallest primitive root g mod prime p (guaranteed sextic non-residue)."""
    phi = p - 1
    factors: list[int] = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def count_j0_order_direct(p: int, c: int) -> int:
    """Exact direct Legendre-symbol point count |E_c(F_p)| for y^2 = x^3 + c."""
    exp = (p - 1) // 2
    total = 1
    for x in range(p):
        rhs = (x * x * x + c) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def cornacchia_eisenstein(p: int) -> tuple[int, int]:
    r0 = tonelli_shanks(-3 % p, p)
    if r0 < p - r0:
        r0 = p - r0
    r_prev, r_cur = p, r0
    limit = math.isqrt(p)
    while r_cur > limit:
        r_prev, r_cur = r_cur, r_prev % r_cur
    u = r_cur
    v_sq = (p - u * u) // 3
    v = math.isqrt(v_sq)
    assert u * u + 3 * v * v == p
    return (u + v, 2 * v)


def eisen_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def eisen_trace(a: int, b: int) -> int:
    return 2 * a - b


def main() -> None:
    t0 = time.perf_counter()

    # First 20 primes p == 1 (mod 6) above 1000
    primes: list[int] = []
    cand = 1001
    while len(primes) < 20:
        if cand % 6 == 1 and is_prime(cand):
            primes.append(cand)
        cand += 1
    assert len(primes) == 20

    primes_verified = 0
    total_twists = 0
    m1_ok = 0
    m2_ok = 0
    m3_ok = 0
    m4_ok = 0
    m5_ok = 0
    order_sum_ok = 0
    cornacchia_match_ok = 0

    for p in primes:
        g = find_primitive_root(p)
        orders: list[int] = []
        traces: list[int] = []
        for i in range(6):
            c = pow(g, i, p)
            order_i = count_j0_order_direct(p, c)
            trace_i = p + 1 - order_i
            orders.append(order_i)
            traces.append(trace_i)
            total_twists += 1

        # Verify all 6 twists are pairwise distinct
        assert len(set(orders)) == 6 and len(set(traces)) == 6

        # Verify exact moments from direct point counts
        assert sum(traces) == 0
        m1_ok += 1
        assert sum(t * t for t in traces) == 12 * p
        m2_ok += 1
        assert sum(t ** 3 for t in traces) == 0
        m3_ok += 1
        assert sum(t ** 4 for t in traces) == 36 * p * p
        m4_ok += 1
        assert sum(t ** 5 for t in traces) == 0
        m5_ok += 1
        assert sum(orders) == 6 * (p + 1)
        order_sum_ok += 1

        # Cross-check against Cornacchia's 6 Eisenstein unit-multiples
        a, b = cornacchia_eisenstein(p)
        unit_pairs = [(a, b), (-a, -b), (-b, a - b), (b, b - a), (b - a, -a), (a - b, a)]
        assert all(eisen_norm(ai, bi) == p for ai, bi in unit_pairs)
        cornacchia_traces = [eisen_trace(ai, bi) for ai, bi in unit_pairs]
        cornacchia_orders = [eisen_norm(ai - 1, bi) for ai, bi in unit_pairs]
        assert set(cornacchia_traces) == set(traces)
        assert set(cornacchia_orders) == set(orders)
        cornacchia_match_ok += 1

        primes_verified += 1

    res = {
        "primes_tested": len(primes),
        "primes_verified": primes_verified,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "twists_per_prime": 6,
        "total_twists_counted": total_twists,
        "sum_t1_zero_ok": m1_ok,
        "sum_t2_eq_12p_ok": m2_ok,
        "sum_t3_zero_ok": m3_ok,
        "sum_t4_eq_36p2_ok": m4_ok,
        "sum_t5_zero_ok": m5_ok,
        "order_sum_eq_6pp1_ok": order_sum_ok,
        "cornacchia_set_match_ok": cornacchia_match_ok,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified 6-unit sextic-twist moments across {primes_verified} primes "
        f"({primes[0]}..{primes[-1]}, {total_twists} curves, 0 violations) in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
