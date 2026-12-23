#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7470 (4-division polynomial and exact E_b[4]).

Finds all roots of f4(b,x) = x^6 + 20 b x^3 - 8 b^2 mod p across 25 primes
p = 1 mod 3 in [100,1000] and all 6 sextic twists (150 curves), and verifies
every lifted F_p point (x,y) has exact order 4.
"""
from __future__ import annotations

import json
import time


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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b0 = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b0 % p, t * b0 * b0 % p, b0 * b0 % p, i
    return r


def double_point(P, p: int):
    if P is None:
        return None
    x, y = P
    if y % p == 0:
        return None
    lam = (3 * x * x) * pow(2 * y, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return x2, y2


def f4(b: int, x: int, p: int) -> int:
    x2 = x * x % p
    x3 = x2 * x % p
    x6 = x3 * x3 % p
    return (x6 + 20 * b * x3 - 8 * b * b) % p


def main() -> None:
    t0 = time.time()
    all_primes = [p for p in range(100, 1001)
                  if p % 3 == 1 and is_prime(p)]
    assert len(all_primes) >= 25
    # Deterministic spread across [100,1000].
    idxs = [i * len(all_primes) // 25 for i in range(25)]
    idxs = sorted(set(idxs))
    while len(idxs) < 25:
        for j in range(len(all_primes)):
            if j not in idxs:
                idxs.append(j)
                break
        idxs.sort()
    primes = [all_primes[i] for i in idxs[:25]]

    total_roots = 0
    total_lifts = 0
    unlifted_roots = 0
    bad_orders = 0
    curves_checked = 0
    curves_with_lifts = 0

    for p in primes:
        g = primitive_root(p)
        for k in range(6):
            b = pow(g, k, p)
            roots = [x for x in range(p) if f4(b, x, p) == 0]
            total_roots += len(roots)
            curves_checked += 1
            had_lift = False
            for x in roots:
                rhs = (x * x % p * x + b) % p
                y = sqrt_mod(rhs, p)
                if y is None:
                    unlifted_roots += 1
                    continue
                assert y != 0
                for yy in (y, (-y) % p):
                    P = (x, yy)
                    assert (yy * yy - (x * x % p * x + b)) % p == 0
                    P2 = double_point(P, p)
                    if P2 is None:
                        bad_orders += 1
                        continue
                    P4 = double_point(P2, p)
                    if P4 is not None:
                        bad_orders += 1
                        continue
                    # P2 must be nonzero 2-torsion (order 2), so exact order 4.
                    if P2[1] % p != 0:
                        bad_orders += 1
                        continue
                    total_lifts += 1
                    had_lift = True
            if had_lift:
                curves_with_lifts += 1

    assert curves_checked == 150
    assert bad_orders == 0
    assert total_lifts > 0
    assert total_roots == total_lifts // 2 + unlifted_roots
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "primes_checked": len(primes),
        "curves_checked": curves_checked,
        "total_f4_roots": total_roots,
        "unlifted_roots": unlifted_roots,
        "lifted_points_checked": total_lifts,
        "exact_order4_lifts": total_lifts,
        "all_lifted_points_order4": True,
        "curves_with_lifted_4torsion": curves_with_lifts,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
