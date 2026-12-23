#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7464 (six units and sextic-twist orders).

Verifies that the six unit associates u*pi in Z[omega] produce the exact six
sextic-twist orders N(u*pi - 1), matching direct affine point counts of the
six curves y^2 = x^3 + g^k across 20 primes p = 1 mod 3 (120 curves), and
recovering all 6 secp256k1 twist orders.
"""
from __future__ import annotations

import json
import time

UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]


def zmul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def zconj(x):
    a, b = x
    return a - b, -b


def znorm(x):
    a, b = x
    return a * a - a * b + b * b


def zsub(x, y):
    return x[0] - y[0], x[1] - y[1]


def zdivmod(alpha, beta):
    N = znorm(beta)
    prod = zmul(alpha, zconj(beta))
    u, v = prod
    m0, n0 = u // N, v // N
    best = None
    bq = (0, 0)
    for m in range(m0 - 2, m0 + 4):
        for n in range(n0 - 2, n0 + 4):
            nr = znorm((u - m * N, v - n * N))
            if best is None or nr < best:
                best = nr
                bq = (m, n)
    q = bq
    return q, zsub(alpha, zmul(q, beta))


def zgcd(alpha, beta):
    a, b = alpha, beta
    while b != (0, 0):
        q, r = zdivmod(a, b)
        assert 4 * znorm(r) <= 3 * znorm(b)
        a, b = b, r
    return a


def factor_p(p: int):
    g = 2
    while True:
        s = pow(g, (p - 1) // 3, p)
        if s != 1 and (s * s + s + 1) % p == 0:
            break
        g += 1
    pi = zgcd((p, 0), (s, -1))
    assert znorm(pi) == p
    return pi


def factorint(n: int):
    d = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            d[p] = d.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        d[n] = d.get(n, 0) + 1
    return d


def primitive_root(p: int) -> int:
    fac = factorint(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
        g += 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_curve(p: int, b: int) -> int:
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def unit_orders(p: int, pi):
    return [znorm(zsub(zmul(u, pi), (1, 0))) for u in UNITS]


def main() -> None:
    t0 = time.time()
    # 20 deterministic small primes p = 1 mod 3; 120 direct affine counts.
    primes = []
    q = 1009
    while len(primes) < 20:
        if q % 3 == 1 and is_prime(q):
            primes.append(q)
        q += 1

    total_curves = 0
    for p in primes:
        pi = factor_p(p)
        pred = sorted(unit_orders(p, pi))
        g = primitive_root(p)
        direct = []
        for k in range(6):
            b = pow(g, k, p)
            assert b != 0
            direct.append(count_curve(p, b))
        assert sorted(direct) == pred, (p, direct, pred)
        assert len(set(pred)) == 6
        total_curves += 6

    # Recover all 6 secp256k1 twist orders via the unit associates.
    secp_p = 2 ** 256 - 2 ** 32 - 977
    secp_n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    pi0 = factor_p(secp_p)
    chosen = None
    for u in UNITS:
        cand = zmul(u, pi0)
        if znorm(zsub(cand, (1, 0))) == secp_n:
            chosen = cand
            break
    assert chosen is not None
    secp_orders = sorted(unit_orders(secp_p, chosen))
    assert len(set(secp_orders)) == 6
    assert secp_n in secp_orders
    assert all(o > 0 and (o - (secp_p + 1)) ** 2 <= 4 * secp_p
               for o in secp_orders)
    assert sum(secp_orders) == 6 * (secp_p + 1)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "primes_checked": len(primes),
        "direct_curves_checked": total_curves,
        "unit_orders_match_direct_counts": True,
        "all_six_orders_distinct": True,
        "secp256k1_six_twist_orders_distinct": True,
        "secp256k1_canonical_order_included": True,
        "secp256k1_sum_orders_6_p_plus_1": True,
        "secp256k1_twist_orders_hex": [hex(o) for o in secp_orders],
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
