#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7443 (Pallas/Vesta absence-of-weakness audit).

Verifies exact primality, non-anomalous traces t_p, t_q != 1, no MOV small
embedding degree 1 <= k <= 10000 (p^k != 1 mod q and q^k != 1 mod p), and
computes the exact six sextic-twist orders of Pallas and Vesta from the six
CM traces +/-t and +/-(t +/- 3u)/2.
"""
from __future__ import annotations

import json
import math
import time

P_PALLAS = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
Q_VESTA = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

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


def recover_u(r: int, expected_t: int) -> int:
    a, b = cornacchia_p(r)
    assert a * a + 3 * b * b == r
    for t, u in ((a - 3 * b, a + b), (a + 3 * b, a - b)):
        assert t * t + 3 * u * u == 4 * r
        if abs(t) == abs(expected_t):
            return abs(u)
    raise ValueError(f"trace recovery failed for {r}")


def first_mov_degree(base: int, mod: int, bound: int) -> int | None:
    """Smallest 1 <= k <= bound with base^k = 1 (mod mod), or None."""
    r = 1
    for k in range(1, bound + 1):
        r = (r * base) % mod
        if r == 1:
            return k
    return None


def sextic_twist_orders(field_p: int, trace: int, u: int) -> list[int]:
    """Exact orders p+1-t_i for the six j=0 sextic-twist CM traces."""
    assert (trace + 3 * u) % 2 == 0 and (trace - 3 * u) % 2 == 0
    traces = [
        trace, -trace,
        (trace + 3 * u) // 2, -(trace + 3 * u) // 2,
        (trace - 3 * u) // 2, -(trace - 3 * u) // 2,
    ]
    orders = [field_p + 1 - t for t in traces]
    assert len(set(orders)) == 6
    for t in traces:
        assert t * t <= 4 * field_p
    for o in orders:
        assert o > 0
    assert sum(orders) == 6 * (field_p + 1)
    return sorted(orders)


def main() -> None:
    t0 = time.time()
    p, q = P_PALLAS, Q_VESTA
    assert is_prime_exact(p) and is_prime_exact(q)
    tp = p + 1 - q
    tq = q + 1 - p
    assert tp + tq == 2
    assert tp != 1 and tq != 1  # non-anomalous

    # Exact CM representations and sextic twist orders.
    up = recover_u(p, tp)
    uq = recover_u(q, tq)
    assert 4 * p == tp * tp + 3 * up * up
    assert 4 * q == tq * tq + 3 * uq * uq
    assert up == uq
    pallas_orders = sextic_twist_orders(p, tp, up)
    vesta_orders = sextic_twist_orders(q, tq, uq)
    assert q in pallas_orders
    assert p in vesta_orders

    # MOV barrier for 1 <= k <= 10000.
    assert first_mov_degree(p, q, 10000) is None
    assert first_mov_degree(q, p, 10000) is None

    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "p_prime_exact": True,
        "q_prime_exact": True,
        "pallas_non_anomalous": True,
        "vesta_non_anomalous": True,
        "pallas_mov_barrier_1_to_10000": True,
        "vesta_mov_barrier_1_to_10000": True,
        "pallas_sextic_twist_count": 6,
        "vesta_sextic_twist_count": 6,
        "pallas_sextic_twist_orders_hex": [hex(o) for o in pallas_orders],
        "vesta_sextic_twist_orders_hex": [hex(o) for o in vesta_orders],
        "twist_orders_distinct_and_hasse_valid": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
