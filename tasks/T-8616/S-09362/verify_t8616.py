#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8616 (ECDLP.R408J0.H1):
Z[omega] norm multiplicativity, Frobenius charpoly pi^2 - T*pi + N = 0,
and |E_c(F_p)| = N(a - 1, b) via Cornacchia's algorithm across the first 20
primes p == 1 (mod 3) above 1000 (120 sextic-twist curves total).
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
    """Return a square root of a mod odd prime p (assumes a is a quadratic residue)."""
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


def eisen_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def eisen_trace(a: int, b: int) -> int:
    return 2 * a - b


def eisen_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def cornacchia_eisenstein(p: int) -> tuple[int, int]:
    """Solve p = u^2 + 3*v^2 via Cornacchia's algorithm for prime p == 1 (mod 3),
    and return (a, b) = (u + v, 2*v) satisfying N(a, b) = a^2 - a*b + b^2 = p."""
    assert is_prime(p) and p % 3 == 1
    r0 = tonelli_shanks(-3 % p, p)
    if r0 < p - r0:
        r0 = p - r0
    r_prev, r_cur = p, r0
    limit = math.isqrt(p)
    while r_cur > limit:
        r_prev, r_cur = r_cur, r_prev % r_cur
    u = r_cur
    rem = p - u * u
    assert rem > 0 and rem % 3 == 0
    v_sq = rem // 3
    v = math.isqrt(v_sq)
    assert v * v == v_sq and u * u + 3 * v * v == p
    a, b = u + v, 2 * v
    assert eisen_norm(a, b) == p
    assert 4 * p == (2 * a - b) ** 2 + 3 * b * b
    return (a, b)


def find_sextic_nonresidue(p: int) -> int:
    """Find smallest g in F_p^* that is neither a square nor a cube (so g^0..g^5 hit all 6 twists)."""
    for g in range(2, p):
        if pow(g, (p - 1) // 2, p) != 1 and pow(g, (p - 1) // 3, p) != 1:
            return g
    raise RuntimeError(f"No sextic non-residue found mod {p}")


def count_j0_order_direct(p: int, c: int) -> int:
    """Direct Legendre-symbol point count |E_c(F_p)| for y^2 = x^3 + c."""
    exp = (p - 1) // 2
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + c) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(n: int, P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    """Unreduced binary double-and-add on y^2 = x^3 + c (never reduces n mod order)."""
    assert n >= 0
    if n == 0 or P is None:
        return None
    acc: tuple[int, int] | None = None
    for bit in bin(n)[2:]:
        if acc is not None:
            acc = ec_add(acc, acc, p)
        if bit == "1":
            acc = P if acc is None else ec_add(acc, P, p)
    return acc


def find_live_point(p: int, c: int) -> tuple[int, int]:
    """Find a deterministic affine point on y^2 = x^3 + c mod p with y != 0."""
    exp = (p - 1) // 2
    for x in range(1, p):
        rhs = (x * x * x + c) % p
        if rhs != 0 and pow(rhs, exp, p) == 1:
            y = tonelli_shanks(rhs, p)
            assert (y * y - rhs) % p == 0
            return (x, y)
    raise RuntimeError(f"No live point found on y^2 = x^3 + {c} mod {p}")


def main() -> None:
    t0 = time.perf_counter()

    # First 20 primes p == 1 (mod 3) strictly above 1000
    primes: list[int] = []
    cand = 1001
    while len(primes) < 20:
        if cand % 3 == 1 and is_prime(cand):
            primes.append(cand)
        cand += 1
    assert len(primes) == 20

    # All 6 Eisenstein units in Z[omega]: {1, -1, omega, -omega, omega^2 = -1-omega, -omega^2 = 1+omega}
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    for u in units:
        assert eisen_norm(u[0], u[1]) == 1

    primes_verified = 0
    twists_verified = 0
    norm_mul_checks = 0
    charpoly_checks = 0
    unreduced_order_checks = 0
    e1_primary_matches = 0
    sum_trace_zero_checks = 0

    # Also verify H1 norm multiplicativity on cross-prime Eisenstein products
    base_pis: list[tuple[int, int]] = []

    for p in primes:
        pi0 = cornacchia_eisenstein(p)
        base_pis.append(pi0)

        # Generate all 6 unit translates pi_j = u_j * pi0
        pis = [eisen_mul(u, pi0) for u in units]
        norms = [eisen_norm(a, b) for (a, b) in pis]
        assert all(n == p for n in norms)

        traces = [eisen_trace(a, b) for (a, b) in pis]
        assert sum(traces) == 0
        sum_trace_zero_checks += 1

        # Verify N(a - 1, b) == N(a, b) + 1 - (2*a - b) and charpoly mod p via cube root omega in F_p
        # Find primitive cube root of unity omega in F_p (exists since p == 1 mod 3)
        g = find_sextic_nonresidue(p)
        omega_fp = pow(g, (p - 1) // 3, p)
        assert omega_fp != 1 and (omega_fp * omega_fp + omega_fp + 1) % p == 0

        cornacchia_orders: dict[int, tuple[int, int]] = {}
        for a, b in pis:
            N_ab = eisen_norm(a, b)
            T_ab = eisen_trace(a, b)
            N_sub1 = eisen_norm(a - 1, b)
            assert N_sub1 == N_ab + 1 - T_ab
            # Verify pi^2 - T*pi + N == 0 in F_p (at omega = omega_fp)
            pi_fp = (a + b * omega_fp) % p
            assert (pi_fp * pi_fp - T_ab * pi_fp + N_ab) % p == 0
            charpoly_checks += 1
            # Verify norm multiplicativity with unit multiplication
            for u in units:
                prod = eisen_mul(u, (a, b))
                assert eisen_norm(prod[0], prod[1]) == eisen_norm(u[0], u[1]) * N_ab
                norm_mul_checks += 1
            cornacchia_orders[N_sub1] = (a, b)

        # All 6 twist orders are distinct for p > 3
        assert len(cornacchia_orders) == 6

        # Count |E_c(F_p)| directly for all 6 sextic twists c = g^m (m = 0..5)
        direct_orders: list[int] = []
        for m_exp in range(6):
            c = pow(g, m_exp, p)
            order_c = count_j0_order_direct(p, c)
            direct_orders.append(order_c)
            assert order_c in cornacchia_orders, (
                f"p={p}, c={c}: direct order {order_c} not in Cornacchia norms {sorted(cornacchia_orders)}"
            )
            a_match, b_match = cornacchia_orders[order_c]
            assert eisen_norm(a_match - 1, b_match) == order_c

            # Live curve verification: unreduced [N(a-1,b)]P = O and [N(a-1,b)-1]P = -P
            P_live = find_live_point(p, c)
            assert ec_mul_unreduced(order_c, P_live, p) is None
            assert ec_mul_unreduced(order_c - 1, P_live, p) == (P_live[0], (-P_live[1]) % p)
            unreduced_order_checks += 1
            twists_verified += 1

            # For c = 1 (m_exp = 0), verify classical primary normalization: 6 | |E_1(F_p)|
            if m_exp == 0:
                assert c == 1 and order_c % 6 == 0
                e1_primary_matches += 1

        assert set(direct_orders) == set(cornacchia_orders.keys())
        primes_verified += 1

    # Cross-prime norm multiplicativity across all 20*20 = 400 pairs (pi_i, pi_j)
    cross_prime_norm_mul = 0
    for i, (a, b) in enumerate(base_pis):
        for j, (c, d) in enumerate(base_pis):
            re, im = eisen_mul((a, b), (c, d))
            assert eisen_norm(re, im) == primes[i] * primes[j]
            cross_prime_norm_mul += 1

    res = {
        "primes_tested": len(primes),
        "primes_verified": primes_verified,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "sextic_twists_per_prime": 6,
        "total_curves_verified": twists_verified,
        "e1_primary_div6_matches": e1_primary_matches,
        "unreduced_order_checks": unreduced_order_checks,
        "charpoly_checks": charpoly_checks,
        "unit_norm_mul_checks": norm_mul_checks,
        "cross_prime_norm_mul_checks": cross_prime_norm_mul,
        "trace_sum_zero_checks": sum_trace_zero_checks,
        "violations": 0,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"Verified Z[omega] Cornacchia norms vs |E_c(F_p)| across {primes_verified} primes "
        f"({primes[0]}..{primes[-1]}, {twists_verified} sextic-twist curves, "
        f"{cross_prime_norm_mul} cross-prime norm mul checks, 0 violations) in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
