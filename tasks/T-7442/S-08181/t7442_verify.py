#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7442 (CM imaginary-part conservation on j=0 2-cycles).

Recover (t_p, u_p), (t_q, u_q) via Cornacchia on Pallas/Vesta, construct 15
deterministic smaller j=0 2-cycles from the Pasta family, verify u_p^2 = u_q^2
on all 16 cycles, and verify exact affine point counts |E_p(F_p)| = q and
|E_q(F_q)| = p (direct enumeration for the 15 small cycles and Hasse plus
prime-order subgroup certification on Pallas/Vesta).
"""
from __future__ import annotations

import json
import math
import time

P_PALLAS = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
Q_VESTA = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

# (k, m, b_p, b_q): p = k^2+k+3m^2+3m+1, q = k^2-k+3m^2+3m+1,
# curves y^2 = x^3 + b over F_p (order q) and F_q (order p).
SMALL_SEEDS = [
    (3, 18, 6, 10), (3, 23, 7, 6), (3, 30, 12, 6),
    (3, 43, 11, 2), (3, 60, 7, 11), (3, 85, 6, 10),
    (3, 100, 5, 2), (3, 106, 3, 7), (3, 109, 3, 10),
    (3, 110, 18, 5), (3, 190, 2, 2), (3, 198, 22, 11),
    (3, 243, 23, 5), (3, 249, 11, 5), (3, 256, 2, 6),
]

FACTORIZATIONS = {
    P_PALLAS: {
        2: 32, 3: 1, 463: 1, 539204044132271846773: 1,
        8999194758858563409123804352480028797519453: 1,
    },
    Q_VESTA: {
        2: 32, 3: 2, 1709: 1, 24859: 1,
        1690502597179744445941507: 1,
        10427374428728808478656897599072717: 1,
    },
    539204044132271846773: {2: 2, 3: 5, 89: 1, 14923: 1, 417677162933: 1},
    8999194758858563409123804352480028797519453: {
        2: 2, 3: 4, 11: 1, 2531: 1, 115603: 1, 1197907: 1,
        22160661629: 1, 325086459374267: 1,
    },
    1690502597179744445941507: {
        2: 1, 3: 1, 13: 1, 4129989133: 1, 5247740253619: 1,
    },
    10427374428728808478656897599072717: {
        2: 2, 294793: 1, 4229279: 1, 399082391: 1, 5239247429827: 1,
    },
}
LUCAS_WITNESSES = {
    P_PALLAS: {
        2: 5, 3: 2, 463: 2, 539204044132271846773: 2,
        8999194758858563409123804352480028797519453: 2,
    },
    Q_VESTA: {
        2: 5, 3: 2, 1709: 2, 24859: 2,
        1690502597179744445941507: 2,
        10427374428728808478656897599072717: 2,
    },
    539204044132271846773: {2: 2, 3: 3, 89: 2, 14923: 2, 417677162933: 2},
    8999194758858563409123804352480028797519453: {
        2: 2, 3: 2, 11: 2, 2531: 2, 115603: 2, 1197907: 2,
        22160661629: 2, 325086459374267: 2,
    },
    1690502597179744445941507: {
        2: 2, 3: 2, 13: 2, 4129989133: 2, 5247740253619: 2,
    },
    10427374428728808478656897599072717: {
        2: 2, 294793: 2, 4229279: 2, 399082391: 2, 5239247429827: 2,
    },
}


def is_prime_mr64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_prime_exact(n: int, stack: tuple[int, ...] = ()) -> bool:
    if n < (1 << 64):
        return is_prime_mr64(n)
    if n in stack:
        raise ValueError("primality certificate cycle")
    factors = FACTORIZATIONS[n]
    prod = 1
    for pr, exp in factors.items():
        if not is_prime_exact(pr, stack + (n,)):
            return False
        prod *= pr ** exp
    if prod != n - 1:
        return False
    for pr in factors:
        a = LUCAS_WITNESSES[n][pr]
        if pow(a, n - 1, n) != 1:
            return False
        if math.gcd(pow(a, (n - 1) // pr, n) - 1, n) != 1:
            return False
    return True


def cornacchia_p(r: int) -> tuple[int, int]:
    """Return nonnegative (a,b) with a^2 + 3 b^2 = r, for prime r = 1 mod 3."""
    z = None
    for g in range(2, 200):
        cand = pow(g, (r - 1) // 3, r)
        if cand != 1 and (cand * cand + cand + 1) % r == 0:
            z = cand
            break
    if z is None:
        raise ValueError("no primitive cube root")
    s = (2 * z + 1) % r
    if (s * s + 3) % r != 0:
        raise ValueError("bad sqrt(-3)")
    for root in (s, r - s):
        a, b = r, root
        while b * b > r:
            a, b = b, a % b
        x = b
        rem = r - x * x
        if rem >= 0 and rem % 3 == 0:
            y2 = rem // 3
            y = math.isqrt(y2)
            if y * y == y2:
                return x, y
    raise ValueError(f"Cornacchia failed for {r}")


def recover_tu(r: int, expected_t: int) -> tuple[int, int]:
    """Recover (|t|, |u|) with t^2 + 3 u^2 = 4r via Cornacchia."""
    a, b = cornacchia_p(r)
    assert a * a + 3 * b * b == r
    candidates = [(a - 3 * b, a + b), (a + 3 * b, a - b)]
    for t, u in candidates:
        assert t * t + 3 * u * u == 4 * r
        if abs(t) == abs(expected_t):
            return abs(t), abs(u)
    raise ValueError(f"Cornacchia trace mismatch for {r}: {expected_t}")


def ec_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def exact_affine_count(p: int, b: int) -> int:
    """Exact |E(F_p)| by summing 1 + chi(x^3+b) over all x, plus infinity."""
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def order_certified_by_hasse(p: int, order: int, b: int) -> bool:
    """If order is prime and a point has order `order`, Hasse pins |E| = order."""
    if not is_prime_exact(order) or b % p == 0:
        return False
    # Find a nonzero point on y^2 = x^3 + b.
    pt = None
    for x in range(1, min(p, 200)):
        rhs = (x * x * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                # Tonelli-Shanks fallback for the Pallas/Vesta primes.
                q, s = p - 1, 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                m, c, t, r = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                while t != 1:
                    i, tt = 0, t
                    while tt != 1:
                        tt = tt * tt % p
                        i += 1
                    b0 = pow(c, 1 << (m - i - 1), p)
                    r = r * b0 % p
                    c = b0 * b0 % p
                    t = t * c % p
                    m = i
                y = r
            if y and (y * y - rhs) % p == 0:
                pt = (x, y)
                break
    if pt is None or ec_mul(order, pt, p) is not None:
        return False
    # Hasse: |#E - (p+1)| <= 2 sqrt(p) < 2(isqrt(p)+1). Since order | #E,
    # check that no multiple k*order with k >= 2 can lie in the Hasse interval.
    upper = p + 1 + 2 * (math.isqrt(p) + 1)
    lower = p + 1 - 2 * (math.isqrt(p) + 1)
    if not (lower < order <= upper):
        return False
    if 2 * order <= upper:
        return False
    return True


def main() -> None:
    t0 = time.time()
    cycles = []
    # Pallas/Vesta: exact prime and order certification, Cornacchia recovery.
    p, q = P_PALLAS, Q_VESTA
    assert is_prime_exact(p) and is_prime_exact(q)
    assert order_certified_by_hasse(p, q, 5)
    assert order_certified_by_hasse(q, p, 5)
    tp, up = recover_tu(p, p + 1 - q)
    tq, uq = recover_tu(q, q + 1 - p)
    assert tp == abs(p + 1 - q) and tq == abs(q + 1 - p)
    assert 4 * p == tp * tp + 3 * up * up
    assert 4 * q == tq * tq + 3 * uq * uq
    assert up * up == uq * uq
    cycles.append((p, q, up * up))

    # 15 deterministic smaller j=0 2-cycles from the Pasta family.
    for k, m, bp, bq in SMALL_SEEDS:
        p = k * k + k + 3 * m * m + 3 * m + 1
        q = k * k - k + 3 * m * m + 3 * m + 1
        assert 10 ** 3 <= q < p <= 10 ** 6
        assert is_prime_mr64(p) and is_prime_mr64(q)
        count_p = exact_affine_count(p, bp)
        count_q = exact_affine_count(q, bq)
        assert count_p == q and count_q == p
        tp_expected = p + 1 - count_p
        tq_expected = q + 1 - count_q
        tp, up = recover_tu(p, tp_expected)
        tq, uq = recover_tu(q, tq_expected)
        assert tp == abs(tp_expected) and tq == abs(tq_expected)
        assert 4 * p == tp * tp + 3 * up * up
        assert 4 * q == tq * tq + 3 * uq * uq
        assert up * up == uq * uq
        cycles.append((p, q, up * up))

    assert len(cycles) == 16
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "total_cycles": len(cycles),
        "cornacchia_recovered": 16,
        "u_square_conservation": True,
        "pallas_vesta_orders_exact": True,
        "small_affine_counts_exact": 30,
        "small_cycles_constructed": 15,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
